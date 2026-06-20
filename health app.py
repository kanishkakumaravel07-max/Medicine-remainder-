"""
💊 Medicine Assistant — Full-Fledged AI-Powered Pill Identifier & Drug Interaction Checker
Features:
  • Camera barcode/QR scanning with NDC → drug name resolution
  • RxNorm drug lookup + OpenFDA for dosage, warnings, side effects
  • Drug-drug interaction checker with severity levels
  • Medicine list management with persistent storage
  • Timed medication reminders with popup + voice alerts
  • Text-to-speech (blind-assist) — all results read aloud
  • Search history for quick re-lookup
  • Fully thread-safe tkinter UI
"""

import tkinter as tk
from tkinter import ttk, messagebox, font
import cv2
from PIL import Image, ImageTk
import threading
import queue
import requests
import requests.utils
import pyttsx3
import datetime
import time
import json
import os
import re
import sys
import io
import hashlib
from urllib.parse import quote as url_quote

# ═══════════════════════════════════════════════
#  CONSTANTS & CONFIG
# ═══════════════════════════════════════════════
RXNORM_BASE = "https://rxnav.nlm.nih.gov/REST"
OPENFDA_BASE = "https://api.fda.gov/drug"
DAILYMED_BASE = "https://dailymed.nlm.nih.gov/dailymed/services/v2"
MEDLINEPLUS_BASE = "https://connect.medlineplus.gov/service"
PILL_IMAGE_DIR = os.path.join(os.path.expanduser("~"), ".medicine_assistant", "pill_images")
DATA_DIR = os.path.join(os.path.expanduser("~"), ".medicine_assistant")
REMINDERS_FILE = os.path.join(DATA_DIR, "reminders.json")
MEDICINES_FILE = os.path.join(DATA_DIR, "medicine_list.json")
HISTORY_FILE = os.path.join(DATA_DIR, "search_history.json")
API_TIMEOUT = 5

# In-memory cache for drug info lookups
_drug_info_cache = {}

# Ensure data directories exist
os.makedirs(DATA_DIR, exist_ok=True)
os.makedirs(PILL_IMAGE_DIR, exist_ok=True)

# Color palette
COLORS = {
    "bg_dark": "#0f1923",
    "bg_panel": "#1a2533",
    "bg_input": "#15202b",
    "accent": "#00b4d8",
    "accent_hover": "#0096c7",
    "success": "#2ec4b6",
    "danger": "#e63946",
    "warning": "#ffb703",
    "gold": "#ffd166",
    "text_primary": "#e0fbfc",
    "text_secondary": "#8ecae6",
    "text_dim": "#4a6074",
}

# ═══════════════════════════════════════════════
#  TEXT-TO-SPEECH ENGINE (Queue-based, Thread-safe)
# ═══════════════════════════════════════════════
class TTSEngine:
    """Persistent TTS thread with a message queue — avoids per-call init overhead."""
    def __init__(self):
        self._queue = queue.Queue()
        self._running = True
        self._thread = threading.Thread(target=self._worker, daemon=True)
        self._thread.start()

    def _worker(self):
        try:
            engine = pyttsx3.init()
            engine.setProperty('rate', 155)
            voices = engine.getProperty('voices')
            # Prefer a female voice if available
            if len(voices) > 1:
                engine.setProperty('voice', voices[1].id)
        except Exception:
            engine = None

        while self._running:
            try:
                text = self._queue.get(timeout=1)
                if text is None:
                    break
                if engine:
                    try:
                        engine.say(text)
                        engine.runAndWait()
                    except Exception:
                        # Re-init engine on failure
                        try:
                            engine = pyttsx3.init()
                            engine.setProperty('rate', 155)
                            engine.say(text)
                            engine.runAndWait()
                        except Exception:
                            pass
            except queue.Empty:
                continue

    def speak(self, text):
        """Queue a message to be spoken."""
        if self._running:
            # Clear old pending messages so we only speak the latest
            while not self._queue.empty():
                try:
                    self._queue.get_nowait()
                except queue.Empty:
                    break
            self._queue.put(text)

    def stop(self):
        self._running = False
        self._queue.put(None)

tts = TTSEngine()

def speak(text):
    tts.speak(text)

# ═══════════════════════════════════════════════
#  API LAYER — RxNorm + OpenFDA
# ═══════════════════════════════════════════════
def api_get(url, timeout=API_TIMEOUT):
    """Safe GET request with timeout and error handling."""
    try:
        r = requests.get(url, timeout=timeout)
        r.raise_for_status()
        return r.json()
    except Exception:
        return None

def api_get_xml_text(url, timeout=API_TIMEOUT):
    """GET request that returns raw text (for XML/HTML responses)."""
    try:
        r = requests.get(url, timeout=timeout)
        r.raise_for_status()
        return r.text
    except Exception:
        return None

def api_get_bytes(url, timeout=API_TIMEOUT):
    """GET request that returns raw bytes (for images)."""
    try:
        r = requests.get(url, timeout=timeout)
        r.raise_for_status()
        return r.content
    except Exception:
        return None

def get_rxcui(drug_name):
    """Get RxCUI code for a drug name using approximate match."""
    # Try exact match first
    url = f"{RXNORM_BASE}/rxcui.json?name={requests.utils.quote(drug_name)}&search=2"
    data = api_get(url)
    if data:
        ids = data.get("idGroup", {}).get("rxnormId", [])
        if ids:
            return ids[0]
    # Try approximate match
    url = f"{RXNORM_BASE}/approximateTerm.json?term={requests.utils.quote(drug_name)}&maxEntries=1"
    data = api_get(url)
    if data:
        candidates = data.get("approximateGroup", {}).get("candidate", [])
        if candidates:
            return candidates[0].get("rxcui")
    return None

def ndc_to_drug_name(ndc_code):
    """Resolve an NDC barcode to a drug name via RxNorm."""
    # Clean NDC — remove dashes, leading zeros
    ndc_clean = ndc_code.replace("-", "").replace(" ", "")
    url = f"{RXNORM_BASE}/ndcstatus.json?ndc={ndc_clean}"
    data = api_get(url)
    if data:
        status = data.get("ndcStatus", {})
        name = status.get("conceptName")
        if name:
            return name
    # Try OpenFDA NDC lookup
    url = f"{OPENFDA_BASE}/ndc.json?search=product_ndc:\"{ndc_code}\"&limit=1"
    data = api_get(url)
    if data and data.get("results"):
        result = data["results"][0]
        brand = result.get("brand_name", "")
        generic = result.get("generic_name", "")
        return brand if brand else generic
    return None

def get_drug_info(drug_name):
    """Get comprehensive drug info from RxNorm + OpenFDA.
    Uses parallel API calls and in-memory caching for speed."""
    # Check cache first — instant return for repeated searches
    cache_key = drug_name.strip().lower()
    if cache_key in _drug_info_cache:
        return _drug_info_cache[cache_key]

    rxcui = get_rxcui(drug_name)
    if not rxcui:
        return None

    # ── Step 1: Get RxNorm properties (needed for name used by other calls) ──
    url = f"{RXNORM_BASE}/rxcui/{rxcui}/properties.json"
    data = api_get(url)
    props = data.get("properties", {}) if data else {}

    info = {
        "name": props.get("name", drug_name),
        "rxcui": rxcui,
        "synonym": props.get("synonym", ""),
        "tty": props.get("tty", ""),
    }

    resolved_name = info["name"]
    search_name = requests.utils.quote(resolved_name.split()[0])

    # ── Step 2: Fire ALL remaining API calls in parallel ──
    results = {}

    def _fetch_drug_class():
        url = f"{RXNORM_BASE}/rxclass/class/byRxcui.json?rxcui={rxcui}"
        results["drug_class"] = api_get(url)

    def _fetch_openfda():
        url = f'{OPENFDA_BASE}/label.json?search=openfda.generic_name:"{search_name}"+openfda.brand_name:"{search_name}"&limit=1'
        results["openfda"] = api_get(url)

    def _fetch_dailymed():
        results["dailymed"] = get_dailymed_info(resolved_name)

    def _fetch_medlineplus():
        results["medlineplus"] = get_medlineplus_info(resolved_name, rxcui)

    threads = [
        threading.Thread(target=_fetch_drug_class, daemon=True),
        threading.Thread(target=_fetch_openfda, daemon=True),
        threading.Thread(target=_fetch_dailymed, daemon=True),
        threading.Thread(target=_fetch_medlineplus, daemon=True),
    ]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=10)

    # ── Process drug class ──
    dc_data = results.get("drug_class")
    if dc_data:
        classes = dc_data.get("rxclassDrugInfoList", {}).get("rxclassDrugInfo", [])
        class_names = set()
        for c in classes[:5]:
            cn = c.get("rxclassMinConceptItem", {}).get("className", "")
            if cn:
                class_names.add(cn)
        info["drug_classes"] = list(class_names)[:3]

    # ── Process OpenFDA ──
    fda_data = results.get("openfda")
    if fda_data and fda_data.get("results"):
        label = fda_data["results"][0]
        info["dosage"] = _extract_fda_field(label, "dosage_and_administration")
        info["warnings"] = _extract_fda_field(label, "warnings")
        info["side_effects"] = _extract_fda_field(label, "adverse_reactions")
        info["description"] = _extract_fda_field(label, "description")
        info["purpose"] = _extract_fda_field(label, "purpose")
        info["manufacturer"] = label.get("openfda", {}).get("manufacturer_name", [""])[0]

    # ── Process DailyMed ──
    dailymed_info = results.get("dailymed")
    if dailymed_info:
        info["pill_shape"] = dailymed_info.get("pill_shape", "")
        info["pill_color"] = dailymed_info.get("pill_color", "")
        info["pill_imprint"] = dailymed_info.get("pill_imprint", "")
        info["pill_score"] = dailymed_info.get("pill_score", "")
        info["pill_size"] = dailymed_info.get("pill_size", "")
        info["pill_image_url"] = dailymed_info.get("pill_image_url", "")
        info["pill_image_path"] = dailymed_info.get("pill_image_path", "")
        info["dailymed_title"] = dailymed_info.get("title", "")
        info["route"] = dailymed_info.get("route", "")
        info["product_type"] = dailymed_info.get("product_type", "")

    # ── Process MedlinePlus ──
    medlineplus_info = results.get("medlineplus")
    if medlineplus_info:
        info["patient_summary"] = medlineplus_info.get("summary", "")
        info["patient_url"] = medlineplus_info.get("url", "")

    # Cache the result
    _drug_info_cache[cache_key] = info
    return info

# ═══════════════════════════════════════════════
#  DAILYMED API — Pill Appearance, Images, Labels
# ═══════════════════════════════════════════════
def get_dailymed_info(drug_name):
    """Get pill appearance, images, and label info from DailyMed.
    Internal sub-calls are parallelized for speed."""
    info = {}

    # Search for the drug in DailyMed
    search_term = drug_name.split()[0] if drug_name else drug_name
    url = f"{DAILYMED_BASE}/spls.json?drug_name={url_quote(search_term)}&pagesize=1"
    data = api_get(url)
    if not data or not data.get("data"):
        return None

    spl = data["data"][0]
    set_id = spl.get("setid", "")
    info["title"] = spl.get("title", "")
    info["product_type"] = spl.get("product_type", "")

    if not set_id:
        return info

    # ── Fire all 3 DailyMed sub-calls in parallel ──
    sub = {}

    def _fetch_media():
        sub["media"] = api_get(f"{DAILYMED_BASE}/spls/{set_id}/media.json")

    def _fetch_ndcs():
        sub["ndcs"] = api_get(f"{DAILYMED_BASE}/spls/{set_id}/ndcs.json")

    def _fetch_spl_detail():
        sub["spl_detail"] = api_get(f"{DAILYMED_BASE}/spls/{set_id}.json")

    threads = [
        threading.Thread(target=_fetch_media, daemon=True),
        threading.Thread(target=_fetch_ndcs, daemon=True),
        threading.Thread(target=_fetch_spl_detail, daemon=True),
    ]
    for t in threads:
        t.start()
    for t in threads:
        t.join(timeout=8)

    # Process media (images)
    media_data = sub.get("media")
    if media_data and media_data.get("data"):
        for media_item in media_data["data"]:
            if not isinstance(media_item, dict):
                continue
            media_url = media_item.get("url", "")
            mime = media_item.get("mime_type", "")
            if media_url and "image" in mime:
                info["pill_image_url"] = media_url
                img_path = _download_pill_image(media_url, set_id)
                if img_path:
                    info["pill_image_path"] = img_path
                break

    # Process NDCs
    ndc_data = sub.get("ndcs")
    if ndc_data and ndc_data.get("data"):
        ndc_info = ndc_data["data"][0] if ndc_data["data"] else {}
        active_ingredients = ndc_info.get("active_ingredients", [])
        if active_ingredients:
            names = [ai.get("name", "") for ai in active_ingredients]
            strengths = [ai.get("strength", "") for ai in active_ingredients]
            info["ingredients"] = ", ".join(f"{n} {s}" for n, s in zip(names, strengths) if n)
        info["route"] = ndc_info.get("route", "")
        packaging = ndc_info.get("packaging", [])
        if packaging:
            info["packaging"] = packaging[0].get("description", "")

    # Process SPL detail (pill appearance)
    spl_detail = sub.get("spl_detail")
    if spl_detail:
        products = spl_detail.get("products", [])
        if not products:
            _extract_pill_appearance(spl_detail, info)
        else:
            for prod in products:
                _extract_pill_appearance(prod, info)
                if info.get("pill_shape"):
                    break

    return info

def _extract_pill_appearance(data, info):
    """Extract pill appearance attributes from a DailyMed product/SPL object."""
    # These fields may be at different nesting levels
    for key_map in [
        ("pill_shape", ["shape", "dosage_form"]),
        ("pill_color", ["color", "color_text"]),
        ("pill_imprint", ["imprint", "imprint_code"]),
        ("pill_score", ["score"]),
        ("pill_size", ["size"]),
    ]:
        target_key, source_keys = key_map
        if not info.get(target_key):
            for sk in source_keys:
                val = data.get(sk, "")
                if val:
                    info[target_key] = str(val)
                    break
    # Also check "active_ingredients" and "dosage_form"
    if not info.get("pill_shape") and data.get("dosage_form"):
        info["pill_shape"] = data["dosage_form"]
    if not info.get("route") and data.get("route"):
        info["route"] = data["route"]

def _download_pill_image(image_url, identifier):
    """Download a pill image and cache it locally."""
    try:
        ext = ".jpg"
        if ".png" in image_url.lower():
            ext = ".png"
        filename = hashlib.md5(image_url.encode()).hexdigest() + ext
        filepath = os.path.join(PILL_IMAGE_DIR, filename)
        # Use cached version if available
        if os.path.exists(filepath) and os.path.getsize(filepath) > 0:
            return filepath
        img_bytes = api_get_bytes(image_url)
        if img_bytes and len(img_bytes) > 100:
            with open(filepath, "wb") as f:
                f.write(img_bytes)
            return filepath
    except Exception:
        pass
    return None

# ═══════════════════════════════════════════════
#  MEDLINEPLUS CONNECT API — Patient-Friendly Info
# ═══════════════════════════════════════════════
def get_medlineplus_info(drug_name, rxcui=None):
    """Get patient-friendly drug info from MedlinePlus Connect."""
    info = {}

    # Try by RxCUI first (most reliable)
    if rxcui:
        url = f"{MEDLINEPLUS_BASE}?mainSearchCriteria.v.cs=2.16.840.1.113883.6.88&mainSearchCriteria.v.c={rxcui}&knowledgeResponseType=application/json"
        data = api_get(url, timeout=10)
        if data:
            result = _parse_medlineplus_response(data)
            if result:
                return result

    # Fallback: search by drug name
    url = f"{MEDLINEPLUS_BASE}?mainSearchCriteria.v.dn={url_quote(drug_name)}&knowledgeResponseType=application/json"
    data = api_get(url, timeout=10)
    if data:
        result = _parse_medlineplus_response(data)
        if result:
            return result

    return None

def _parse_medlineplus_response(data):
    """Parse a MedlinePlus Connect JSON response."""
    try:
        feed = data.get("feed", {})
        entries = feed.get("entry", [])
        if not entries:
            return None
        entry = entries[0]
        title = entry.get("title", {}).get("_value", "")
        summary = entry.get("summary", {}).get("_value", "")
        # Clean HTML from summary
        summary = re.sub(r'<[^>]+>', ' ', summary)
        summary = re.sub(r'\s+', ' ', summary).strip()
        # Limit length
        if len(summary) > 1200:
            summary = summary[:1200] + "..."
        link = ""
        links = entry.get("link", [])
        if links:
            link = links[0].get("href", "")
        return {
            "title": title,
            "summary": summary,
            "url": link,
        }
    except Exception:
        return None

def _extract_fda_field(label, field):
    """Extract and clean an OpenFDA label field."""
    val = label.get(field, [])
    if isinstance(val, list) and val:
        text = val[0]
    elif isinstance(val, str):
        text = val
    else:
        return ""
    # Clean HTML tags
    text = re.sub(r'<[^>]+>', ' ', text)
    # Limit length for display
    if len(text) > 800:
        text = text[:800] + "..."
    return text.strip()

def check_interactions(drug_names):
    """Check interactions between multiple drugs via RxNorm."""
    rxcuis = []
    for name in drug_names:
        cid = get_rxcui(name)
        if cid:
            rxcuis.append(cid)
    if len(rxcuis) < 2:
        return []
    joined = "+".join(rxcuis)
    url = f"{RXNORM_BASE}/interaction/list.json?rxcuis={joined}"
    data = api_get(url)
    if not data:
        return []
    interactions = []
    groups = data.get("fullInteractionTypeGroup", [])
    for group in groups:
        for itype in group.get("fullInteractionType", []):
            comment = itype.get("comment", "")
            pairs = itype.get("interactionPair", [])
            for pair in pairs:
                severity = pair.get("severity", "N/A")
                desc = pair.get("description", comment)
                desc = simplify_warning(desc)
                # Get drug names in the pair
                concepts = pair.get("interactionConcept", [])
                drug_pair = []
                for concept in concepts:
                    mn = concept.get("minConceptItem", {}).get("name", "")
                    if mn:
                        drug_pair.append(mn)
                interactions.append({
                    "severity": severity,
                    "description": desc,
                    "drugs": drug_pair,
                })
    return interactions

def simplify_warning(text):
    """Convert medical jargon to plain language."""
    replacements = {
        "hemorrhagic risk": "dangerous bleeding risk",
        "concurrent use": "taking both together",
        "may increase": "can increase",
        "may decrease": "can decrease",
        "serum concentration": "drug level in blood",
        "adverse effects": "harmful side effects",
        "QTc-prolonging": "heart rhythm disrupting",
        "hypoglycemic": "blood sugar lowering",
        "CNS depression": "slowing of brain activity",
        "nephrotoxicity": "kidney damage",
        "hepatotoxicity": "liver damage",
        "anticoagulant": "blood-thinning",
        "concomitant": "simultaneous",
        "potentiate": "strengthen the effect of",
        "contraindicated": "should NOT be used together",
        "thrombocytopenia": "low platelet count",
        "hyponatremia": "low sodium levels",
        "serotonergic": "serotonin-affecting",
    }
    for term, simple in replacements.items():
        text = re.sub(re.escape(term), simple, text, flags=re.IGNORECASE)
    return text

# ═══════════════════════════════════════════════
#  LOCAL DATA STORAGE
# ═══════════════════════════════════════════════
def _load_json(filepath, default=None):
    if default is None:
        default = []
    try:
        if os.path.exists(filepath):
            with open(filepath, "r", encoding="utf-8") as f:
                return json.load(f)
    except (json.JSONDecodeError, IOError):
        pass
    return default

def _save_json(filepath, data):
    try:
        with open(filepath, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
    except IOError:
        pass

def load_reminders():
    return _load_json(REMINDERS_FILE, [])

def save_reminders(reminders):
    _save_json(REMINDERS_FILE, reminders)

def load_medicines():
    return _load_json(MEDICINES_FILE, [])

def save_medicines(medicines):
    _save_json(MEDICINES_FILE, medicines)

def load_history():
    return _load_json(HISTORY_FILE, [])

def save_history(history):
    _save_json(HISTORY_FILE, history)

def add_to_history(name):
    history = load_history()
    # Remove if already exists (move to top)
    history = [h for h in history if h.get("name", "").lower() != name.lower()]
    history.insert(0, {
        "name": name,
        "time": datetime.datetime.now().strftime("%Y-%m-%d %H:%M"),
    })
    # Keep last 20
    save_history(history[:20])

# ═══════════════════════════════════════════════
#  REMINDER CHECKER THREAD
# ═══════════════════════════════════════════════
def reminder_checker(app):
    """Background thread that monitors reminders and triggers alerts."""
    while app.running:
        try:
            now = datetime.datetime.now().strftime("%H:%M")
            today = datetime.datetime.now().strftime("%Y-%m-%d")
            reminders = load_reminders()
            changed = False
            for rem in reminders:
                triggered_date = rem.get("triggered_date", "")
                if rem.get("time") == now and triggered_date != today:
                    msg = f"Time to take {rem['medicine']}!"
                    app.safe_ui(lambda m=msg: app.show_reminder_popup(m))
                    speak(f"Reminder! Time to take {rem['medicine']}")
                    rem["triggered_date"] = today
                    changed = True
            if changed:
                save_reminders(reminders)
        except Exception:
            pass
        time.sleep(15)

# ═══════════════════════════════════════════════
#  MAIN APPLICATION
# ═══════════════════════════════════════════════
class MedicineApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Medicine Assistant — AI-Powered Pill Identifier & Drug Checker")
        self.root.geometry("1200x800")
        self.root.minsize(900, 650)
        self.root.configure(bg=COLORS["bg_dark"])

        self.running = True
        self.cap = None
        self.camera_running = False
        self.current_medicine = tk.StringVar(value="")
        self.medicine_list = []
        self.scan_cooldown = False
        self._last_info = None
        self._camera_after_id = None

        # Build UI
        self._build_styles()
        self._build_ui()
        self._load_saved_data()

        # Start reminder thread
        threading.Thread(target=reminder_checker, args=(self,), daemon=True).start()

        # Handle window close
        self.root.protocol("WM_DELETE_WINDOW", self._on_closing)

        # Keyboard shortcuts
        self.root.bind("<F5>", lambda e: self.start_camera())
        self.root.bind("<Escape>", lambda e: self.stop_camera())

    # ── THREAD-SAFE UI ─────────────────────────
    def safe_ui(self, callback):
        """Schedule a callback on the main tkinter thread."""
        if self.running:
            try:
                self.root.after(0, callback)
            except Exception:
                pass

    def set_status(self, msg, color=None):
        """Thread-safe status bar update."""
        def _update():
            self.status_var.set(msg)
            if color:
                self.status_bar.configure(bg=color, fg=COLORS["bg_dark"])
        self.safe_ui(_update)

    def _set_text(self, widget, text):
        """Thread-safe text widget update."""
        def _update():
            widget.configure(state="normal")
            widget.delete("1.0", "end")
            widget.insert("end", text)
            widget.configure(state="disabled")
        self.safe_ui(_update)

    # ── STYLES ─────────────────────────────────
    def _build_styles(self):
        style = ttk.Style()
        style.theme_use("clam")

        style.configure("TNotebook", background=COLORS["bg_dark"],
                        borderwidth=0, padding=0)
        style.configure("TNotebook.Tab",
                        background=COLORS["bg_panel"],
                        foreground=COLORS["text_secondary"],
                        padding=[12, 6],
                        font=("Segoe UI", 9, "bold"))
        style.map("TNotebook.Tab",
                  background=[("selected", COLORS["accent"])],
                  foreground=[("selected", COLORS["bg_dark"])])

    # ── UI BUILDER ─────────────────────────────
    def _build_ui(self):
        # Fonts
        self.title_font = font.Font(family="Segoe UI", size=16, weight="bold")
        self.label_font = font.Font(family="Segoe UI", size=10, weight="bold")
        self.small_font = font.Font(family="Consolas", size=9)
        self.tiny_font = font.Font(family="Segoe UI", size=8)

        # ── HEADER ──
        header = tk.Frame(self.root, bg=COLORS["accent"], height=50)
        header.pack(fill="x")
        header.pack_propagate(False)

        header_inner = tk.Frame(header, bg=COLORS["accent"])
        header_inner.pack(expand=True)
        tk.Label(header_inner,
                 text="MEDICINE ASSISTANT",
                 font=self.title_font, bg=COLORS["accent"],
                 fg=COLORS["bg_dark"]).pack(side="left")
        tk.Label(header_inner,
                 text="  |  AI-Powered Pill Identifier & Drug Interaction Checker",
                 font=self.tiny_font, bg=COLORS["accent"],
                 fg="#0a3d5c").pack(side="left", pady=(3, 0))

        # ── MAIN BODY ──
        body = tk.Frame(self.root, bg=COLORS["bg_dark"])
        body.pack(fill="both", expand=True, padx=8, pady=6)

        # LEFT PANEL — Camera + Manual Entry
        left = tk.Frame(body, bg=COLORS["bg_dark"])
        left.pack(side="left", fill="both", expand=True)

        # Camera section
        cam_header = tk.Frame(left, bg=COLORS["bg_dark"])
        cam_header.pack(fill="x", pady=(0, 4))
        tk.Label(cam_header, text="BARCODE / QR SCANNER",
                 font=self.label_font, bg=COLORS["bg_dark"],
                 fg=COLORS["accent"]).pack(side="left")

        # Camera display
        self.cam_frame = tk.Frame(left, bg=COLORS["bg_panel"],
                                  highlightbackground=COLORS["text_dim"],
                                  highlightthickness=1)
        self.cam_frame.pack(padx=4, pady=2)

        self.cam_canvas = tk.Label(self.cam_frame, bg=COLORS["bg_panel"],
                                   width=520, height=380,
                                   text="Camera feed will appear here\n\nPress [F5] or click START CAMERA",
                                   fg=COLORS["text_dim"], font=self.small_font,
                                   compound="center")
        self.cam_canvas.pack(padx=2, pady=2)

        # Camera buttons
        btn_row = tk.Frame(left, bg=COLORS["bg_dark"])
        btn_row.pack(pady=5)
        self._btn(btn_row, "START CAMERA [F5]", self.start_camera,
                  COLORS["accent"]).pack(side="left", padx=3)
        self._btn(btn_row, "STOP [Esc]", self.stop_camera,
                  COLORS["danger"]).pack(side="left", padx=3)
        self._btn(btn_row, "CAPTURE & SCAN", self.capture_scan,
                  COLORS["success"]).pack(side="left", padx=3)

        # Manual entry section
        manual_frame = tk.Frame(left, bg=COLORS["bg_panel"], bd=0)
        manual_frame.pack(fill="x", padx=4, pady=6)
        tk.Label(manual_frame, text="  TYPE MEDICINE NAME:",
                 font=self.tiny_font, bg=COLORS["bg_panel"],
                 fg=COLORS["text_secondary"]).pack(anchor="w", pady=(8, 3))

        entry_row = tk.Frame(manual_frame, bg=COLORS["bg_panel"])
        entry_row.pack(fill="x", padx=8, pady=(0, 8))
        self.manual_entry = tk.Entry(entry_row, font=self.label_font,
                                     bg=COLORS["bg_input"], fg="white",
                                     insertbackground="white", relief="flat",
                                     width=30)
        self.manual_entry.pack(side="left", padx=(0, 6), ipady=6)
        self.manual_entry.bind("<Return>", lambda e: self.manual_search())
        self._btn(entry_row, "SEARCH", self.manual_search,
                  COLORS["accent"]).pack(side="left")

        # Search history dropdown
        hist_frame = tk.Frame(manual_frame, bg=COLORS["bg_panel"])
        hist_frame.pack(fill="x", padx=8, pady=(0, 8))
        tk.Label(hist_frame, text="Recent:", font=self.tiny_font,
                 bg=COLORS["bg_panel"], fg=COLORS["text_dim"]).pack(side="left")
        self.history_var = tk.StringVar()
        self.history_combo = ttk.Combobox(hist_frame, textvariable=self.history_var,
                                          state="readonly", width=30,
                                          font=self.tiny_font)
        self.history_combo.pack(side="left", padx=4)
        self.history_combo.bind("<<ComboboxSelected>>", self._on_history_select)

        # ── RIGHT PANEL — Tabbed Notebook ──
        right = tk.Frame(body, bg=COLORS["bg_dark"], width=480)
        right.pack(side="right", fill="both", padx=(6, 0))
        right.pack_propagate(False)

        self.notebook = ttk.Notebook(right)
        self.notebook.pack(fill="both", expand=True)

        # TAB 1 — Drug Info
        self._build_drug_info_tab()

        # TAB 2 — Interactions & Medicine List
        self._build_interactions_tab()

        # TAB 3 — Reminders
        self._build_reminders_tab()

        # ── STATUS BAR ──
        self.status_var = tk.StringVar(value="Ready — Start camera or type a medicine name")
        self.status_bar = tk.Label(self.root, textvariable=self.status_var,
                                   font=self.tiny_font, bg=COLORS["accent"],
                                   fg=COLORS["bg_dark"], anchor="w", padx=10,
                                   pady=3)
        self.status_bar.pack(fill="x", side="bottom")

    def _build_drug_info_tab(self):
        """Tab 1 — Comprehensive drug information."""
        tab = tk.Frame(self.notebook, bg=COLORS["bg_dark"])
        self.notebook.add(tab, text="  Drug Info  ")

        # Drug name header
        self.drug_name_var = tk.StringVar(value="No medicine searched yet")
        tk.Label(tab, textvariable=self.drug_name_var,
                 font=font.Font(family="Segoe UI", size=13, weight="bold"),
                 bg=COLORS["bg_dark"], fg=COLORS["accent"],
                 anchor="w").pack(fill="x", padx=8, pady=(8, 2))

        # Info text (scrollable)
        info_container = tk.Frame(tab, bg=COLORS["bg_dark"])
        info_container.pack(fill="both", expand=True, padx=4, pady=2)

        info_scroll = tk.Scrollbar(info_container)
        info_scroll.pack(side="right", fill="y")

        self.info_box = tk.Text(info_container, bg=COLORS["bg_panel"],
                                fg=COLORS["text_primary"], font=self.small_font,
                                relief="flat", wrap="word", state="disabled",
                                padx=10, pady=8, spacing1=2, spacing3=2,
                                yscrollcommand=info_scroll.set)
        self.info_box.pack(fill="both", expand=True)
        info_scroll.configure(command=self.info_box.yview)

        # Configure text tags for formatting
        self.info_box.tag_configure("heading", font=("Segoe UI", 10, "bold"),
                                    foreground=COLORS["accent"], spacing1=8)
        self.info_box.tag_configure("label", font=("Segoe UI", 9, "bold"),
                                    foreground=COLORS["text_secondary"])
        self.info_box.tag_configure("value", foreground=COLORS["text_primary"])
        self.info_box.tag_configure("warning_text",
                                    foreground=COLORS["warning"],
                                    font=("Consolas", 9))
        self.info_box.tag_configure("success_text",
                                    foreground=COLORS["success"])

        # Buttons
        btn_row = tk.Frame(tab, bg=COLORS["bg_dark"])
        btn_row.pack(fill="x", padx=4, pady=4)
        self._btn(btn_row, "+ ADD TO MY LIST", self.add_to_list,
                  COLORS["success"]).pack(side="left", padx=2)
        self._btn(btn_row, "SPEAK INFO", self._speak_current_info,
                  COLORS["gold"]).pack(side="left", padx=2)

    def _build_interactions_tab(self):
        """Tab 2 — Interactions & medicine list."""
        tab = tk.Frame(self.notebook, bg=COLORS["bg_dark"])
        self.notebook.add(tab, text="  Interactions  ")

        # Medicine List
        tk.Label(tab, text="YOUR MEDICINE LIST",
                 font=self.label_font, bg=COLORS["bg_dark"],
                 fg=COLORS["success"]).pack(anchor="w", padx=8, pady=(8, 2))

        list_frame = tk.Frame(tab, bg=COLORS["bg_panel"])
        list_frame.pack(fill="x", padx=8, pady=2)

        self.med_listbox = tk.Listbox(list_frame, bg=COLORS["bg_panel"],
                                      fg=COLORS["text_primary"],
                                      font=self.small_font, height=6,
                                      relief="flat",
                                      selectbackground=COLORS["accent"],
                                      selectforeground=COLORS["bg_dark"],
                                      activestyle="none")
        self.med_listbox.pack(side="left", fill="both", expand=True)
        sb = tk.Scrollbar(list_frame, command=self.med_listbox.yview)
        sb.pack(side="right", fill="y")
        self.med_listbox.configure(yscrollcommand=sb.set)
        self.med_listbox.bind("<Double-1>", self._on_med_list_double_click)

        med_btn_row = tk.Frame(tab, bg=COLORS["bg_dark"])
        med_btn_row.pack(fill="x", padx=8, pady=4)
        self._btn(med_btn_row, "REMOVE SELECTED", self.remove_from_list,
                  COLORS["danger"]).pack(side="left", padx=2)
        self._btn(med_btn_row, "CHECK ALL INTERACTIONS", self.check_all_interactions,
                  COLORS["warning"]).pack(side="left", padx=2)

        # Interaction results
        tk.Label(tab, text="INTERACTION WARNINGS",
                 font=self.label_font, bg=COLORS["bg_dark"],
                 fg=COLORS["danger"]).pack(anchor="w", padx=8, pady=(10, 2))

        warn_container = tk.Frame(tab, bg=COLORS["bg_dark"])
        warn_container.pack(fill="both", expand=True, padx=8, pady=2)

        warn_scroll = tk.Scrollbar(warn_container)
        warn_scroll.pack(side="right", fill="y")

        self.warn_box = tk.Text(warn_container, bg=COLORS["bg_panel"],
                                fg=COLORS["warning"], font=self.small_font,
                                relief="flat", wrap="word", state="disabled",
                                padx=10, pady=8, height=8,
                                yscrollcommand=warn_scroll.set)
        self.warn_box.pack(fill="both", expand=True)
        warn_scroll.configure(command=self.warn_box.yview)

        self.warn_box.tag_configure("severe",
                                    foreground=COLORS["danger"],
                                    font=("Consolas", 9, "bold"))
        self.warn_box.tag_configure("moderate",
                                    foreground=COLORS["warning"],
                                    font=("Consolas", 9))
        self.warn_box.tag_configure("safe",
                                    foreground=COLORS["success"])

    def _build_reminders_tab(self):
        """Tab 3 — Medication reminders."""
        tab = tk.Frame(self.notebook, bg=COLORS["bg_dark"])
        self.notebook.add(tab, text="  Reminders  ")

        # Set reminder form
        tk.Label(tab, text="SET NEW REMINDER",
                 font=self.label_font, bg=COLORS["bg_dark"],
                 fg=COLORS["gold"]).pack(anchor="w", padx=8, pady=(8, 4))

        form = tk.Frame(tab, bg=COLORS["bg_panel"])
        form.pack(fill="x", padx=8, pady=2)

        # Medicine name
        tk.Label(form, text="Medicine:", font=self.small_font,
                 bg=COLORS["bg_panel"],
                 fg=COLORS["text_secondary"]).grid(row=0, column=0, sticky="w",
                                                    pady=5, padx=8)
        self.rem_med = tk.Entry(form, font=self.small_font,
                                bg=COLORS["bg_input"], fg="white",
                                insertbackground="white", width=22, relief="flat")
        self.rem_med.grid(row=0, column=1, padx=8, ipady=4, sticky="ew")

        # Time
        tk.Label(form, text="Time (HH:MM):", font=self.small_font,
                 bg=COLORS["bg_panel"],
                 fg=COLORS["text_secondary"]).grid(row=1, column=0, sticky="w",
                                                    pady=5, padx=8)
        self.rem_time = tk.Entry(form, font=self.small_font,
                                 bg=COLORS["bg_input"], fg="white",
                                 insertbackground="white", width=10, relief="flat")
        self.rem_time.grid(row=1, column=1, padx=8, ipady=4, sticky="w")

        # Dosage note
        tk.Label(form, text="Note (optional):", font=self.small_font,
                 bg=COLORS["bg_panel"],
                 fg=COLORS["text_secondary"]).grid(row=2, column=0, sticky="w",
                                                    pady=5, padx=8)
        self.rem_note = tk.Entry(form, font=self.small_font,
                                 bg=COLORS["bg_input"], fg="white",
                                 insertbackground="white", width=22, relief="flat")
        self.rem_note.grid(row=2, column=1, padx=8, ipady=4, sticky="ew")

        form.columnconfigure(1, weight=1)

        self._btn(form, "SET REMINDER", self.set_reminder,
                  COLORS["gold"]).grid(row=3, column=0, columnspan=2,
                                        pady=8, padx=8, sticky="ew")

        # Active reminders list
        tk.Label(tab, text="ACTIVE REMINDERS",
                 font=self.label_font, bg=COLORS["bg_dark"],
                 fg=COLORS["gold"]).pack(anchor="w", padx=8, pady=(12, 2))

        rem_list_frame = tk.Frame(tab, bg=COLORS["bg_panel"])
        rem_list_frame.pack(fill="both", expand=True, padx=8, pady=2)

        self.rem_listbox = tk.Listbox(rem_list_frame, bg=COLORS["bg_panel"],
                                      fg=COLORS["gold"], font=self.small_font,
                                      height=6, relief="flat",
                                      selectbackground=COLORS["accent"],
                                      selectforeground=COLORS["bg_dark"],
                                      activestyle="none")
        self.rem_listbox.pack(side="left", fill="both", expand=True)
        rem_sb = tk.Scrollbar(rem_list_frame, command=self.rem_listbox.yview)
        rem_sb.pack(side="right", fill="y")
        self.rem_listbox.configure(yscrollcommand=rem_sb.set)

        rem_btn_row = tk.Frame(tab, bg=COLORS["bg_dark"])
        rem_btn_row.pack(fill="x", padx=8, pady=4)
        self._btn(rem_btn_row, "DELETE SELECTED", self.delete_reminder,
                  COLORS["danger"]).pack(side="left", padx=2)

    # ── BUTTON FACTORY ─────────────────────────
    def _btn(self, parent, text, cmd, color):
        btn = tk.Button(parent, text=text, command=cmd,
                        bg=color, fg=COLORS["bg_dark"],
                        font=("Segoe UI", 9, "bold"),
                        relief="flat", padx=12, pady=5, cursor="hand2",
                        activebackground=color, activeforeground=COLORS["bg_dark"],
                        bd=0)
        # Hover effect
        lighter = color  # Already good contrast
        btn.bind("<Enter>", lambda e, b=btn, c=color: b.configure(
            bg=COLORS.get("accent_hover", c)))
        btn.bind("<Leave>", lambda e, b=btn, c=color: b.configure(bg=c))
        return btn

    # ═══════════════════════════════════════════
    #  CAMERA
    # ═══════════════════════════════════════════
    def start_camera(self):
        if self.camera_running:
            return
        self.set_status("Opening camera...", COLORS["accent"])
        self.cap = cv2.VideoCapture(0, cv2.CAP_DSHOW)
        if not self.cap.isOpened():
            # Fallback without DirectShow
            self.cap = cv2.VideoCapture(0)
        if not self.cap.isOpened():
            messagebox.showerror("Camera Error",
                                 "Cannot open camera!\n\n"
                                 "Make sure your webcam is connected\n"
                                 "and not being used by another app.")
            self.set_status("Camera error — check connection")
            return
        self.cap.set(cv2.CAP_PROP_FRAME_WIDTH, 640)
        self.cap.set(cv2.CAP_PROP_FRAME_HEIGHT, 480)
        self.camera_running = True
        self.set_status("Camera running — point at medicine barcode or QR code...",
                        COLORS["accent"])
        self._camera_poll()

    def _camera_poll(self):
        """Use tkinter's after() for camera frames — no threading needed, fully safe."""
        if not self.camera_running or not self.cap or not self.cap.isOpened():
            return
        ret, frame = self.cap.read()
        if not ret:
            self._camera_after_id = self.root.after(33, self._camera_poll)
            return

        # Auto barcode detection
        if not self.scan_cooldown:
            detected = self._detect_barcodes(frame)
            if detected:
                self.scan_cooldown = True
                data = detected[0]
                self._handle_barcode(data)
                self.root.after(4000, self._reset_cooldown)

        # Display frame
        rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
        img = Image.fromarray(rgb)
        img = img.resize((520, 380), Image.LANCZOS)
        imgtk = ImageTk.PhotoImage(image=img)
        self.cam_canvas.configure(image=imgtk, text="")
        self.cam_canvas.image = imgtk

        self._camera_after_id = self.root.after(33, self._camera_poll)

    def stop_camera(self):
        self.camera_running = False
        if self._camera_after_id:
            try:
                self.root.after_cancel(self._camera_after_id)
            except Exception:
                pass
            self._camera_after_id = None
        if self.cap:
            self.cap.release()
            self.cap = None
        self.cam_canvas.configure(image="",
                                  text="Camera stopped\n\nPress [F5] to restart")
        self.cam_canvas.image = None
        self.set_status("Camera stopped")

    def _detect_barcodes(self, frame):
        """Detect barcodes/QR codes using OpenCV's built-in detectors."""
        results = []
        # QR code detection
        try:
            qr = cv2.QRCodeDetector()
            data, points, _ = qr.detectAndDecode(frame)
            if data:
                results.append(data.strip())
        except Exception:
            pass
        # 1D barcode detection (OpenCV 4.8+)
        try:
            bd = cv2.barcode.BarcodeDetector()
            ok, decoded_info, decoded_type, points = bd.detectAndDecodeMulti(frame)
            if ok and decoded_info:
                for info in decoded_info:
                    if info:
                        results.append(info.strip())
        except (AttributeError, Exception):
            pass
        return results

    def capture_scan(self):
        if not self.camera_running or not self.cap:
            messagebox.showinfo("Info", "Please start the camera first (F5).")
            return
        ret, frame = self.cap.read()
        if ret:
            detected = self._detect_barcodes(frame)
            if detected:
                self._handle_barcode(detected[0])
            else:
                self.set_status("No barcode found — try manual entry")
                messagebox.showinfo("Scan Result",
                                    "No barcode detected.\n\n"
                                    "Please type the medicine name manually.")

    def _reset_cooldown(self):
        self.scan_cooldown = False

    # ═══════════════════════════════════════════
    #  BARCODE HANDLER
    # ═══════════════════════════════════════════
    def _handle_barcode(self, data):
        self.set_status(f"Barcode scanned: {data} — resolving...")
        speak("Barcode detected. Looking up medicine.")
        # Try to resolve barcode to medicine name
        med_name = self._resolve_barcode(data)
        self.current_medicine.set(med_name)
        self.manual_entry.delete(0, "end")
        self.manual_entry.insert(0, med_name)
        threading.Thread(target=self._lookup_medicine, args=(med_name,),
                         daemon=True).start()

    def _resolve_barcode(self, barcode_data):
        """Resolve a barcode to a medicine name."""
        # If already a name-like string
        if re.match(r"^[A-Za-z][A-Za-z\s\-]+$", barcode_data):
            return barcode_data.strip()
        # Try NDC resolution (common on US medicine packaging)
        name = ndc_to_drug_name(barcode_data)
        if name:
            return name
        # Try RxNorm direct lookup
        rxcui = get_rxcui(barcode_data)
        if rxcui:
            url = f"{RXNORM_BASE}/rxcui/{rxcui}/properties.json"
            data = api_get(url)
            if data:
                return data.get("properties", {}).get("name", barcode_data)
        return barcode_data.strip()

    # ═══════════════════════════════════════════
    #  MEDICINE SEARCH & LOOKUP
    # ═══════════════════════════════════════════
    def manual_search(self):
        name = self.manual_entry.get().strip()
        if not name:
            messagebox.showwarning("Input", "Please enter a medicine name.")
            return
        self.set_status(f"Searching for '{name}'...", COLORS["accent"])
        threading.Thread(target=self._lookup_medicine, args=(name,),
                         daemon=True).start()

    def _lookup_medicine(self, name):
        self.set_status(f"Fetching info for '{name}'...")
        info = get_drug_info(name)
        if info:
            self._last_info = info
            self.current_medicine.set(info["name"])
            add_to_history(info["name"])
            self.safe_ui(lambda: self._display_drug_info(info))
            self.safe_ui(self._refresh_history_combo)
            self.safe_ui(lambda: self.rem_med.delete(0, "end"))
            self.safe_ui(lambda: self.rem_med.insert(0, info["name"]))
            speak(f"Found {info['name']}. Medicine identified successfully.")
            self.set_status(f"Found: {info['name']}", COLORS["success"])
            # Auto check interactions
            if self.medicine_list:
                all_meds = self.medicine_list + [info["name"]]
                self._check_interactions(all_meds)
        else:
            self._set_text(self.info_box,
                           f"'{name}' not found in database.\n\n"
                           f"Tips:\n"
                           f"  - Try the generic name (e.g., 'acetaminophen' instead of 'Tylenol')\n"
                           f"  - Check spelling\n"
                           f"  - Try common names:\n"
                           f"    Aspirin, Ibuprofen, Metformin, Amoxicillin,\n"
                           f"    Lisinopril, Omeprazole, Atorvastatin")
            self.safe_ui(lambda: self.drug_name_var.set(f"Not found: {name}"))
            speak(f"Medicine {name} not found. Please check the spelling.")
            self.set_status(f"Not found: {name}", COLORS["danger"])

    def _display_drug_info(self, info):
        """Format and display comprehensive drug information."""
        self.drug_name_var.set(info["name"].upper())
        self.notebook.select(0)  # Switch to Drug Info tab

        self.info_box.configure(state="normal")
        self.info_box.delete("1.0", "end")

        # Basic info
        self.info_box.insert("end", "IDENTIFICATION\n", "heading")
        self.info_box.insert("end", "  Name:      ", "label")
        self.info_box.insert("end", f"{info['name']}\n", "value")
        self.info_box.insert("end", "  RxCUI:     ", "label")
        self.info_box.insert("end", f"{info['rxcui']}\n", "value")
        if info.get("synonym"):
            self.info_box.insert("end", "  Synonym:   ", "label")
            self.info_box.insert("end", f"{info['synonym']}\n", "value")
        if info.get("manufacturer"):
            self.info_box.insert("end", "  Maker:     ", "label")
            self.info_box.insert("end", f"{info['manufacturer']}\n", "value")

        # Drug classes
        if info.get("drug_classes"):
            self.info_box.insert("end", "\nDRUG CLASS\n", "heading")
            for cls in info["drug_classes"]:
                self.info_box.insert("end", f"  - {cls}\n", "value")

        # Purpose / Description
        if info.get("purpose"):
            self.info_box.insert("end", "\nPURPOSE\n", "heading")
            self.info_box.insert("end", f"  {info['purpose']}\n", "value")
        elif info.get("description"):
            self.info_box.insert("end", "\nDESCRIPTION\n", "heading")
            self.info_box.insert("end", f"  {info['description']}\n", "value")

        # Dosage
        if info.get("dosage"):
            self.info_box.insert("end", "\nDOSAGE & ADMINISTRATION\n", "heading")
            self.info_box.insert("end", f"  {info['dosage']}\n", "value")

        # Warnings
        if info.get("warnings"):
            self.info_box.insert("end", "\nWARNINGS\n", "heading")
            self.info_box.insert("end", f"  {info['warnings']}\n", "warning_text")

        # Side effects
        if info.get("side_effects"):
            self.info_box.insert("end", "\nSIDE EFFECTS\n", "heading")
            self.info_box.insert("end", f"  {info['side_effects']}\n", "warning_text")

        self.info_box.insert("end", "\n", "value")
        self.info_box.insert("end", "Medicine found in database", "success_text")
        self.info_box.configure(state="disabled")

    def _speak_current_info(self):
        """Read the current drug info aloud."""
        if self._last_info:
            info = self._last_info
            text = f"{info['name']}."
            if info.get("purpose"):
                text += f" Purpose: {info['purpose'][:200]}."
            if info.get("dosage"):
                text += f" Dosage: {info['dosage'][:200]}."
            if info.get("warnings"):
                text += f" Warning: {info['warnings'][:200]}."
            speak(text)
        else:
            speak("No medicine information available. Please search for a medicine first.")

    # ═══════════════════════════════════════════
    #  INTERACTIONS
    # ═══════════════════════════════════════════
    def _check_interactions(self, med_list):
        self.set_status("Checking drug interactions...")
        interactions = check_interactions(med_list)
        if interactions:
            self._display_interactions(interactions)
            speak("Warning! Drug interaction detected. Check the Interactions tab.")
        else:
            self._set_text(self.warn_box,
                           "No dangerous interactions found\n"
                           "between your current medicines.\n\n"
                           "Always consult your doctor or pharmacist\n"
                           "for professional medical advice.")
            speak("No dangerous interactions found.")
        self.set_status("Interaction check complete", COLORS["success"])

    def _display_interactions(self, interactions):
        """Format and display interaction warnings."""
        def _update():
            self.warn_box.configure(state="normal")
            self.warn_box.delete("1.0", "end")
            for i, ix in enumerate(interactions[:8]):
                sev = ix["severity"].upper()
                drugs = " + ".join(ix.get("drugs", []))
                if "high" in sev.lower() or "contraindicated" in ix["description"].lower():
                    tag = "severe"
                    icon = "[HIGH RISK]"
                elif sev == "N/A":
                    tag = "moderate"
                    icon = "[CAUTION]"
                else:
                    tag = "moderate"
                    icon = f"[{sev}]"
                self.warn_box.insert("end", f"{icon}", tag)
                if drugs:
                    self.warn_box.insert("end", f"  ({drugs})\n", tag)
                else:
                    self.warn_box.insert("end", "\n", tag)
                self.warn_box.insert("end", f"  {ix['description']}\n\n", "moderate")
            self.warn_box.configure(state="disabled")
        self.safe_ui(_update)

    def check_all_interactions(self):
        if len(self.medicine_list) < 2:
            messagebox.showinfo("Info",
                                "Add at least 2 medicines to your list\n"
                                "to check for interactions.")
            return
        self.notebook.select(1)  # Switch to interactions tab
        threading.Thread(target=self._check_interactions,
                         args=(list(self.medicine_list),), daemon=True).start()

    # ═══════════════════════════════════════════
    #  MEDICINE LIST
    # ═══════════════════════════════════════════
    def add_to_list(self):
        name = self.current_medicine.get().strip()
        if not name:
            name = self.manual_entry.get().strip()
        if not name:
            messagebox.showwarning("Input", "No medicine selected.\nSearch for one first.")
            return
        if name.lower() not in [m.lower() for m in self.medicine_list]:
            self.medicine_list.append(name)
            self.med_listbox.insert("end", f"  {name}")
            save_medicines(self.medicine_list)
            self.set_status(f"Added '{name}' to your list", COLORS["success"])
            speak(f"{name} added to your medicine list.")
        else:
            messagebox.showinfo("Info", f"'{name}' is already in your list.")

    def remove_from_list(self):
        sel = self.med_listbox.curselection()
        if not sel:
            messagebox.showinfo("Info", "Select a medicine to remove.")
            return
        idx = sel[0]
        name = self.medicine_list.pop(idx)
        self.med_listbox.delete(idx)
        save_medicines(self.medicine_list)
        self.set_status(f"Removed '{name}'")

    def _on_med_list_double_click(self, event):
        """Double-click a medicine in the list to look it up."""
        sel = self.med_listbox.curselection()
        if sel:
            idx = sel[0]
            name = self.medicine_list[idx]
            self.manual_entry.delete(0, "end")
            self.manual_entry.insert(0, name)
            self.manual_search()

    # ═══════════════════════════════════════════
    #  REMINDERS
    # ═══════════════════════════════════════════
    def set_reminder(self):
        med = self.rem_med.get().strip()
        time_str = self.rem_time.get().strip()
        note = self.rem_note.get().strip()
        if not med or not time_str:
            messagebox.showwarning("Input", "Enter medicine name and time (HH:MM).")
            return
        if not re.match(r"^\d{2}:\d{2}$", time_str):
            messagebox.showwarning("Format", "Time must be in HH:MM format\n(e.g., 09:00 or 14:30)")
            return
        # Validate time range
        try:
            h, m = map(int, time_str.split(":"))
            if not (0 <= h <= 23 and 0 <= m <= 59):
                raise ValueError
        except ValueError:
            messagebox.showwarning("Invalid Time", "Hour must be 00-23, minute 00-59.")
            return

        reminders = load_reminders()
        reminder = {"medicine": med, "time": time_str, "triggered_date": "", "note": note}
        reminders.append(reminder)
        # Sort by time
        reminders.sort(key=lambda r: r.get("time", ""))
        save_reminders(reminders)
        self._refresh_reminders_ui()
        self.set_status(f"Reminder set: {med} at {time_str}", COLORS["gold"])
        speak(f"Reminder set for {med} at {time_str}.")
        self.rem_med.delete(0, "end")
        self.rem_time.delete(0, "end")
        self.rem_note.delete(0, "end")

    def delete_reminder(self):
        sel = self.rem_listbox.curselection()
        if not sel:
            messagebox.showinfo("Info", "Select a reminder to delete.")
            return
        idx = sel[0]
        reminders = load_reminders()
        if idx < len(reminders):
            removed = reminders.pop(idx)
            save_reminders(reminders)
            self.set_status(f"Deleted reminder for {removed.get('medicine', '')}")
        self._refresh_reminders_ui()

    def _refresh_reminders_ui(self):
        self.rem_listbox.delete(0, "end")
        reminders = load_reminders()
        now = datetime.datetime.now()
        for rem in reminders:
            note = f" — {rem.get('note', '')}" if rem.get("note") else ""
            # Calculate time until
            try:
                h, m = map(int, rem["time"].split(":"))
                rem_time = now.replace(hour=h, minute=m, second=0, microsecond=0)
                if rem_time < now:
                    rem_time += datetime.timedelta(days=1)
                delta = rem_time - now
                hours_left = int(delta.total_seconds() // 3600)
                mins_left = int((delta.total_seconds() % 3600) // 60)
                time_left = f"(in {hours_left}h {mins_left}m)"
            except Exception:
                time_left = ""
            self.rem_listbox.insert("end",
                                    f"  {rem['time']}  |  {rem['medicine']}{note}  {time_left}")

    def show_reminder_popup(self, msg):
        """Show a top-level reminder popup with sound."""
        popup = tk.Toplevel(self.root)
        popup.title("Medicine Reminder")
        popup.geometry("400x180")
        popup.configure(bg=COLORS["gold"])
        popup.attributes("-topmost", True)
        popup.resizable(False, False)

        # Center on screen
        popup.update_idletasks()
        x = (popup.winfo_screenwidth() // 2) - 200
        y = (popup.winfo_screenheight() // 2) - 90
        popup.geometry(f"+{x}+{y}")

        tk.Label(popup, text="MEDICATION REMINDER",
                 font=("Segoe UI", 12, "bold"),
                 bg=COLORS["gold"], fg=COLORS["bg_dark"]).pack(pady=(15, 5))
        tk.Label(popup, text=msg,
                 font=("Segoe UI", 11),
                 bg=COLORS["gold"], fg=COLORS["bg_dark"],
                 wraplength=360).pack(expand=True)
        tk.Button(popup, text="TAKEN", command=popup.destroy,
                  bg=COLORS["success"], fg="white",
                  font=("Segoe UI", 10, "bold"),
                  relief="flat", padx=30, pady=5).pack(pady=12)

    # ═══════════════════════════════════════════
    #  SEARCH HISTORY
    # ═══════════════════════════════════════════
    def _refresh_history_combo(self):
        history = load_history()
        names = [h["name"] for h in history[:15]]
        self.history_combo["values"] = names

    def _on_history_select(self, event):
        name = self.history_var.get()
        if name:
            self.manual_entry.delete(0, "end")
            self.manual_entry.insert(0, name)
            self.manual_search()

    # ═══════════════════════════════════════════
    #  DATA LOAD / SAVE
    # ═══════════════════════════════════════════
    def _load_saved_data(self):
        # Load medicine list
        self.medicine_list = load_medicines()
        for m in self.medicine_list:
            self.med_listbox.insert("end", f"  {m}")
        # Load reminders
        self._refresh_reminders_ui()
        # Load history
        self._refresh_history_combo()

    # ═══════════════════════════════════════════
    #  CLEANUP
    # ═══════════════════════════════════════════
    def _on_closing(self):
        """Graceful shutdown — release camera, stop TTS, close window."""
        self.running = False
        self.camera_running = False
        if self._camera_after_id:
            try:
                self.root.after_cancel(self._camera_after_id)
            except Exception:
                pass
        if self.cap:
            try:
                self.cap.release()
            except Exception:
                pass
        tts.stop()
        try:
            self.root.destroy()
        except Exception:
            pass

# ═══════════════════════════════════════════════
#  ENTRY POINT
# ═══════════════════════════════════════════════
if __name__ == "__main__":
    root = tk.Tk()

    # Set window icon (suppress error if not available)
    try:
        root.iconbitmap(default="")
    except Exception:
        pass

    app = MedicineApp(root)
    root.mainloop()
 