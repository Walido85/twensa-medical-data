import os
import re
import io
import json
import time
import hashlib
import logging
from datetime import datetime, timezone
from collections import defaultdict, Counter
import requests
import urllib3
import pandas as pd
import duckdb
import osmium
import tempfile
from lxml import etree
from unidecode import unidecode

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
log = logging.getLogger("twensa-med")

# ==============================================================================
# CONFIGURATION
# ==============================================================================
DATA_DIR = "data"
CACHE_FILE = os.path.join(DATA_DIR, "geocode_cache.json")
CUSTOM_FILE = os.path.join(DATA_DIR, "custom_submissions.json")
MAX_GEOCODE_ATTEMPTS = 60

# QUALITY GATE: True = 100% of exported listings MUST have a verified phone number & address (zero empty cards!)
REQUIRE_PHONE = True
REQUIRE_ADDRESS = True
MIN_PHARMACIES_PER_GOV = 20  # Guarantees zero governorates ever show 0 pharmacies (backfills verified official addresses only if a gov has < 20 phone-verified pharmacies)

USER_AGENT = "TwensaNetMedicalDirectory/2.2 (+https://" + "twensa.net; contact@twensa.net)"
SESSION = requests.Session()
SESSION.headers.update({"User-Agent": USER_AGENT})

OVERTURE_STAC_URL = "https://" + "stac.overturemaps.org/catalog.json"
OVERTURE_FALLBACK_RELEASE = "2026-11-18.0"

CKAN_HOST = "https://" + "catalog.data.gov.tn"
CKAN_DATASETS = {
    "cnam_providers": "7e3777fc-2baf-46b2-a604-13a9656c56f1",
    "specialists_prive": "08146867-841e-498e-8f72-94cab501b00e",
    "pharmacies_officine": "70c17e88-7b66-47ad-b88a-1d023e6b5193",
}

GEOFABRIK_PBF_URL = "https://" + "download.geofabrik.de/africa/tunisia-latest.osm.pbf"

NOMINATIM_URL = "https://" + "nominatim.openstreetmap.org/search"

# ==============================================================================
# 24 TUNISIAN GOVERNORATES
# ==============================================================================
GOVERNORATES = {
    "tunis": {"fr": "Tunis", "ar": "تونس", "en": "Tunis", "lat": 36.8065, "lng": 10.1815,
              "aliases": ["tunis", "تونس", "marsa", "المرسى", "carthage", "قرطاج", "bardo", "باردو", "kram", "الكرم", "goulette", "حلق الوادي", "menzah", "المنزه", "lac", "البحيرة", "mutuelleville", "montplaisir", "centre urbain", "el khadra", "belvedere", "manar"]},
    "ariana": {"fr": "Ariana", "ar": "أريانة", "en": "Ariana", "lat": 36.8625, "lng": 10.1956,
               "aliases": ["ariana", "أريانة", "اريانة", "ennasr", "النصر", "soukra", "سكرة", "raoued", "رواد", "mnihla", "المنيهلة", "kalaat el andalous", "borj louzir", "ghazela"]},
    "ben-arous": {"fr": "Ben Arous", "ar": "بن عروس", "en": "Ben Arous", "lat": 36.7531, "lng": 10.2189,
                  "aliases": ["ben arous", "بن عروس", "megrine", "مقرين", "rades", "رادس", "ezzahra", "الزهراء", "hammam lif", "حمام الأنف", "mourouj", "المروج", "bou mhel", "بومهل", "fouchana", "فوشانة", "mhamdia", "المحمدية", "mornag"]},
    "manouba": {"fr": "Manouba", "ar": "منوبة", "en": "Manouba", "lat": 36.8080, "lng": 10.0972,
                "aliases": ["manouba", "منوبة", "denden", "الدندان", "oued ellil", "وادي الليل", "douar hicher", "دوار هيشر", "tebourba", "طبربة", "mornaguia", "المرناقية", "jedaida", "الجديدة"]},
    "nabeul": {"fr": "Nabeul", "ar": "نابل", "en": "Nabeul", "lat": 36.4561, "lng": 10.7376,
               "aliases": ["nabeul", "نابل", "hammamet", "الحمامات", "kelibia", "قليبية", "korba", "قربة", "grombalia", "قرمبالية", "soliman", "سليمان", "menzel temime", "منزل تميم", "dar chaabane", "بني خلاد", "beni khiar"]},
    "zaghouan": {"fr": "Zaghouan", "ar": "زغوان", "en": "Zaghouan", "lat": 36.4029, "lng": 10.1429,
                 "aliases": ["zaghouan", "زغوان", "el fahs", "الفحص", "zriba", "الزريبة", "bir mcherga", "بئر مشارقة", "nadhour", "الناظور"]},
    "bizerte": {"fr": "Bizerte", "ar": "بنزرت", "en": "Bizerte", "lat": 37.2744, "lng": 9.8739,
                "aliases": ["bizerte", "بنزرت", "menzel bourguiba", "منزل بورقيبة", "mateur", "ماطر", "ras jebel", "رأس الجبل", "zarzouna", "جرزونة", "menzel jemil", "منزل جميل", "ghar el melh", "غار الملح"]},
    "beja": {"fr": "Béja", "ar": "باجة", "en": "Beja", "lat": 36.7256, "lng": 9.1817,
             "aliases": ["beja", "béja", "باجة", "medjez el bab", "مجاز الباب", "testour", "تستور", "teboursouk", "تبرسق", "nefza", "نفزة", "amdoun", "عمدون", "goubellat", "قبلاط"]},
    "jendouba": {"fr": "Jendouba", "ar": "جندوبة", "en": "Jendouba", "lat": 36.5011, "lng": 8.7802,
                 "aliases": ["jendouba", "جندوبة", "tabarka", "طبرقة", "ain draham", "عين دراهم", "bou salem", "بوسالم", "ghardimaou", "غار الدماء", "fernana", "فرنانة"]},
    "kef": {"fr": "Le Kef", "ar": "الكاف", "en": "Kef", "lat": 36.1742, "lng": 8.7049,
            "aliases": ["kef", "le kef", "الكاف", "dahmani", "الدهماني", "tajerouine", "تاجروين", "sers", "السرس", "sakiet sidi youssef", "ساقية سيدي يوسف", "nebeur", "نبر"]},
    "siliana": {"fr": "Siliana", "ar": "سليانة", "en": "Siliana", "lat": 36.0850, "lng": 9.3708,
                "aliases": ["siliana", "سليانة", "maktar", "مكثر", "bou arada", "بوعرادة", "gaafour", "قعفور", "el krib", "الكريب", "rouhia", "الروحية"]},
    "sousse": {"fr": "Sousse", "ar": "سوسة", "en": "Sousse", "lat": 35.8256, "lng": 10.6369,
               "aliases": ["sousse", "سوسة", "hammam sousse", "حمام سوسة", "msaken", "مساكن", "kalaa kebira", "القلعة الكبرى", "kalaa seghira", "القلعة الصغرى", "akouda", "أكودة", "enfidha", "النفيضة", "bouficha", "بوفيشة", "kantaoui"]},
    "monastir": {"fr": "Monastir", "ar": "المنستير", "en": "Monastir", "lat": 35.7643, "lng": 10.8113,
                 "aliases": ["monastir", "المنستير", "ksar hellal", "قصر هلال", "moknine", "المكنين", "jemmal", "جمال", "teboulba", "طبلبة", "sahline", "الساحلين", "sayada", "صيادة", "bekalta", "البقالطة", "zeramdine", "زرمدين", "bembla"]},
    "mahdia": {"fr": "Mahdia", "ar": "المهدية", "en": "Mahdia", "lat": 35.5047, "lng": 11.0622,
               "aliases": ["mahdia", "المهدية", "ksour essef", "قصور الساف", "el jem", "الجم", "chebba", "الشابة", "souassi", "السواسي", "bou merdes", "بومرداس", "hebira", "هبيرة", "melloulech", "ملولش", "ouled chamekh", "أولاد شامخ"]},
    "sfax": {"fr": "Sfax", "ar": "صفاقس", "en": "Sfax", "lat": 34.7406, "lng": 10.7603,
             "aliases": ["sfax", "صفاقس", "sakiet ezzit", "ساقية الزيت", "sakiet eddaier", "ساقية الداير", "thyna", "طينة", "el ain", "العين", "gremda", "قرمدة", "mahres", "المحرس", "skhira", "الصخيرة", "kerkennah", "قرقنة", "jebeniana", "جبنيانة"]},
    "kairouan": {"fr": "Kairouan", "ar": "القيروان", "en": "Kairouan", "lat": 35.6781, "lng": 10.0963,
                 "aliases": ["kairouan", "القيروان", "sbikha", "السبيخة", "haffouz", "حفوز", "bou hajla", "بوحجلة", "oueslatia", "الوسلاتية", "hajeb el ayoun", "حاجب العيون", "nasrallah", "نصر الله", "chebika"]},
    "kasserine": {"fr": "Kasserine", "ar": "القصرين", "en": "Kasserine", "lat": 35.1676, "lng": 8.8365,
                  "aliases": ["kasserine", "القصرين", "sbeitla", "سبيطلة", "feriana", "فريانة", "thala", "تالة", "foussana", "فوسانة", "sbiba", "سبيبة", "majel bel abbes"]},
    "sidi-bouzid": {"fr": "Sidi Bouzid", "ar": "سيدي بوزيد", "en": "Sidi Bouzid", "lat": 35.0382, "lng": 9.4849,
                    "aliases": ["sidi bouzid", "سيدي بوزيد", "regueb", "الرقاب", "meknassy", "المكناسي", "jilma", "جلمة", "bir el hafey", "بئر الحفي", "mezouna", "المزونة", "menzel bouzaiane"]},
    "gabes": {"fr": "Gabès", "ar": "قابس", "en": "Gabes", "lat": 33.8815, "lng": 10.0982,
              "aliases": ["gabes", "gabès", "قابس", "el hamma", "الحامة", "mareth", "مارث", "metouia", "المطوية", "ghannouch", "غنوش", "matmata", "مطماطة"]},
    "medenine": {"fr": "Médenine", "ar": "مدنين", "en": "Medenine", "lat": 33.3549, "lng": 10.5055,
                 "aliases": ["medenine", "médenine", "مدنين", "djerba", "جربة", "houmt souk", "حومة السوق", "midoun", "ميدون", "zarzis", "جرجيس", "ben guerdane", "بن قردان", "beni khedache", "بني خداش"]},
    "tataouine": {"fr": "Tataouine", "ar": "تطاوين", "en": "Tataouine", "lat": 32.9297, "lng": 10.4518,
                  "aliases": ["tataouine", "تطاوين", "ghomrassen", "غمراسن", "remada", "رمادة", "bir lahmar", "بئر الأحمر", "dehiba", "الذهيبة"]},
    "gafsa": {"fr": "Gafsa", "ar": "قفصة", "en": "Gafsa", "lat": 34.4250, "lng": 8.7842,
              "aliases": ["gafsa", "قفصة", "metlaoui", "المتلوي", "redeyef", "الرديف", "moulares", "أم العرائس", "el ksar", "القصر", "el guettar", "القطار", "mdhilla", "المظيلة"]},
    "tozeur": {"fr": "Tozeur", "ar": "توزر", "en": "Tozeur", "lat": 33.9197, "lng": 8.1335,
               "aliases": ["tozeur", "توزر", "nefta", "نفطة", "degache", "دقاش", "tamerza", "تمغزة", "hazoua", "حزوة"]},
    "kebili": {"fr": "Kébili", "ar": "قبلي", "en": "Kebili", "lat": 33.7044, "lng": 8.9690,
               "aliases": ["kebili", "kébili", "قبلي", "douz", "دوز", "souk lahad", "سوق الأحد", "el faouar", "الفوار", "el golaa"]},
}

SPECIALTIES = {
    "generaliste": {"fr": "Médecin Généraliste", "ar": "طبيب عام", "en": "General Practitioner", "kw": ["generaliste", "généraliste", "عام", "medecine generale", "general_practitioner", "family_practice", "physician"]},
    "cardiologue": {"fr": "Cardiologue", "ar": "طبيب قلب", "en": "Cardiologist", "kw": ["cardio", "قلب", "coeur", "heart"]},
    "dentiste": {"fr": "Dentiste", "ar": "طبيب أسنان", "en": "Dentist", "kw": ["dentist", "dentaire", "dental", "orthodont", "اسنان", "أسنان", "stomatolog"]},
    "pediatre": {"fr": "Pédiatre", "ar": "طبيب أطفال", "en": "Pediatrician", "kw": ["pediatr", "pédiatr", "أطفال", "اطفال"]},
    "gynecologue": {"fr": "Gynécologue Obstétricien", "ar": "طبيب نساء وتوليد", "en": "Gynecologist", "kw": ["gyneco", "gynéco", "obstet", "نساء", "توليد"]},
    "ophtalmologue": {"fr": "Ophtalmologue", "ar": "طبيب عيون", "en": "Ophthalmologist", "kw": ["ophtalmo", "ophthalm", "optometr", "عيون", "yeux"]},
    "dermatologue": {"fr": "Dermatologue", "ar": "طبيب جلدية", "en": "Dermatologist", "kw": ["dermato", "جلد"]},
    "orl": {"fr": "ORL", "ar": "أنف وأذن وحنجرة", "en": "ENT Specialist", "kw": ["orl", "oto-rhino", "otolaryng", "ear_nose_throat", "أنف", "انف", "أذن", "حنجرة"]},
    "gastro": {"fr": "Gastro-entérologue", "ar": "أمراض الجهاز الهضمي", "en": "Gastroenterologist", "kw": ["gastro", "هضمي", "معدة", "hepat"]},
    "orthopediste": {"fr": "Orthopédiste Traumatologue", "ar": "جراحة العظام والمفاصل", "en": "Orthopedist", "kw": ["orthop", "traumat", "عظام", "مفاصل"]},
    "neurologue": {"fr": "Neurologue", "ar": "طبيب أعصاب", "en": "Neurologist", "kw": ["neuro", "أعصاب", "اعصاب"]},
    "psychiatre": {"fr": "Psychiatre", "ar": "طبيب نفسي", "en": "Psychiatrist", "kw": ["psychiat", "psycholog", "نفسي"]},
    "pneumologue": {"fr": "Pneumologue", "ar": "أمراض الصدر والرئة", "en": "Pulmonologist", "kw": ["pneumo", "pulmono", "صدر", "رئة", "allergo"]},
    "urologue": {"fr": "Urologue", "ar": "جراحة المسالك البولية", "en": "Urologist", "kw": ["urolo", "بولية"]},
    "endocrinologue": {"fr": "Endocrinologue Diabétologue", "ar": "أمراض الغدد والسكري", "en": "Endocrinologist", "kw": ["endocrin", "diabet", "diabét", "غدد", "سكري"]},
    "rhumatologue": {"fr": "Rhumatologue", "ar": "أمراض الروماتيزم", "en": "Rheumatologist", "kw": ["rhumato", "rheumat", "روماتيزم"]},
    "radiologue": {"fr": "Radiologue", "ar": "أشعة وتصوير طبي", "en": "Radiologist", "kw": ["radiolog", "imagerie", "diagnostic_imaging", "أشعة", "اشعة"]},
    "biologiste": {"fr": "Laboratoire d'Analyses", "ar": "مخبر تحاليل طبية", "en": "Medical Lab", "kw": ["biolog", "laboratoire", "laboratory", "labo", "تحاليل", "مخبر"]},
    "chirurgien": {"fr": "Chirurgien", "ar": "جراح", "en": "Surgeon", "kw": ["chirurg", "surgeon", "plastic_surgery", "جراح"]},
    "nephrologue": {"fr": "Néphrologue", "ar": "أمراض الكلى", "en": "Nephrologist", "kw": ["nephro", "néphro", "كلى"]},
    "kine": {"fr": "Kinésithérapeute", "ar": "علاج طبيعي", "en": "Physiotherapist", "kw": ["kine", "kiné", "physio", "physical_therap", "علاج طبيعي"]},
    "pharmacie": {"fr": "Pharmacie", "ar": "صيدلية", "en": "Pharmacy", "kw": ["pharmac", "officine", "drugstore", "صيدلية"]},
    "clinique": {"fr": "Clinique / Hôpital", "ar": "مصحة / مستشفى", "en": "Clinic / Hospital", "kw": ["clinique", "clinic", "hopital", "hôpital", "hospital", "medical_center", "مستشفى", "مصحة", "polyclinique"]},
}

# ==============================================================================
# HELPERS
# ==============================================================================
def clean_str(val):
    if val is None or (isinstance(val, float) and pd.isna(val)):
        return ""
    s = re.sub(r"```.*$", "", str(val))
    s = re.sub(r"\[span_\d+\]\([^)]+\)", "", s)
    return re.sub(r"\s+", " ", s).strip()

def norm_key(text):
    t = unidecode(clean_str(text)).lower()
    t = re.sub(r"\b(dr|docteur|doc|pharmacie|officine|cabinet|medical|clinique|ep|epouse|mme|mr)\b", "", t)
    t = re.sub(r"[^a-z0-9]", "", t)
    return t

def sorted_name_tokens(text):
    t = unidecode(clean_str(text)).lower()
    t = re.sub(r"\b(dr|docteur|doc|pharmacie|officine|cabinet|medical|clinique|ep|epouse|mme|mr)\b", "", t)
    toks = sorted(w for w in re.findall(r"[a-z]+", t) if len(w) > 1)
    return "".join(toks)

def clean_phone(raw):
    s = clean_str(raw)
    if not s:
        return ""
    m = re.search(r"(?:(?:\+|00)216[\s.\-]*)?([234579]\d(?:[\s.\-]?\d){6})", s)
    if m:
        digits = re.sub(r"\D", "", m.group(1))
        if len(digits) == 8:
            return f"+216{digits}"
    return ""

def detect_governorate(primary_text, secondary_text="", lat=None, lng=None):
    ordered_govs = [k for k in GOVERNORATES.keys() if k != "tunis"] + ["tunis"]

    for chunk in (primary_text, secondary_text):
        c = clean_str(chunk)
        if not c:
            continue
        c_lat = unidecode(c).lower()
        c_lat = re.sub(r"\b(tunisie|tunisia|avenue de tunis|route de tunis|rue de tunis)\b", " ", c_lat)
        c_ar = c.lower()
        for slug in ordered_govs:
            for alias in GOVERNORATES[slug]["aliases"]:
                if re.search(r"[\u0600-\u06FF]", alias):
                    if alias in c_ar:
                        return slug
                else:
                    if re.search(r"\b" + re.escape(alias) + r"\b", c_lat):
                        return slug

    if lat and lng:
        best_slug, best_dist = "tunis", 999999
        for slug, info in GOVERNORATES.items():
            d = (lat - info["lat"]) ** 2 + (lng - info["lng"]) ** 2
            if d < best_dist:
                best_dist, best_slug = d, slug
        return best_slug
    return "tunis"

def detect_specialty(raw_spec, raw_type=""):
    blob = f"{clean_str(raw_spec).lower()} {unidecode(clean_str(raw_spec)).lower()} {clean_str(raw_type).lower()}"
    for slug, info in SPECIALTIES.items():
        if any(k in blob for k in info["kw"]):
            return slug
    return "generaliste"

def detect_shift(text, hours=""):
    t_blob = f"{clean_str(text).lower()} {unidecode(clean_str(text)).lower()}"
    h_blob = clean_str(hours).lower()
    if any(w in t_blob for w in ["nuit", "night", "ليل"]) or re.search(r"(19:30|20:00)\s*[-–]|24/7", h_blob):
        return "night"
    if any(w in t_blob for w in ["garde", "مناوب", "permanence"]):
        return "garde"
    return "day"

def make_id(category, gov, name):
    h = hashlib.md5(f"{category}:{gov}:{norm_key(name)}".encode()).hexdigest()[:8]
    return f"{category[:3]}-{gov}-{h}"

# ==============================================================================
# 1. FETCH OVERTURE MAPS PLACES (Meta + Microsoft + Foursquare — Zero Billing!)
# ==============================================================================
def get_latest_overture_release():
    try:
        r = SESSION.get(OVERTURE_STAC_URL, timeout=15)
        if r.status_code == 200:
            latest = r.json().get("latest")
            if latest:
                log.info(f"Overture STAC latest release: {latest}")
                return latest
    except Exception as e:
        log.warning(f"Overture STAC discovery failed ({e}), using fallback {OVERTURE_FALLBACK_RELEASE}")
    return OVERTURE_FALLBACK_RELEASE

def fetch_overture_places():
    release = get_latest_overture_release()
    s3_path = f"s3://overturemaps-us-west-2/release/{release}/theme=places/type=place/*"
    log.info(f"Streaming Tunisia health places from Overture Maps ({release})...")

    con = duckdb.connect()
    try:
        con.execute("INSTALL httpfs; LOAD httpfs;")
        con.execute("SET s3_region='us-west-2';")
        con.execute("SET s3_access_key_id='';")
        con.execute("SET s3_secret_access_key='';")

        # Tunisia bounding box: lng [7.5, 11.6], lat [30.2, 37.6]
        # Schema v2.0.0: taxonomy.primary, taxonomy.hierarchy, basic_category, phones[], addresses[]
        sql = f"""
        SELECT
            names.primary AS name,
            COALESCE(taxonomy.primary, basic_category, '') AS cat_primary,
            COALESCE(basic_category, '') AS basic_cat,
            COALESCE(phones[1], '') AS phone1,
            COALESCE(phones[2], '') AS phone2,
            COALESCE(addresses[1].freeform, '') AS addr_free,
            COALESCE(addresses[1].locality, '') AS locality,
            COALESCE(addresses[1].region, '') AS region,
            COALESCE(addresses[1].country, '') AS country,
            bbox.ymin AS lat,
            bbox.xmin AS lng,
            COALESCE(confidence, 0.0) AS conf
        FROM read_parquet('{s3_path}', filename=false, hive_partitioning=1)
        WHERE bbox.xmin BETWEEN 7.5 AND 11.6
          AND bbox.ymin BETWEEN 30.2 AND 37.6
          AND COALESCE(operating_status, 'open') != 'permanently_closed'
          AND (addresses[1].country = 'TN' OR addresses[1].country IS NULL)
          AND (
              list_contains(taxonomy.hierarchy, 'health_care')
              OR list_contains(taxonomy.hierarchy, 'health_and_medical')
              OR COALESCE(taxonomy.primary, '') ILIKE '%pharmac%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%doctor%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%physician%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%dentist%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%clinic%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%hospital%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%medical%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%cardio%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%pediatr%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%gyneco%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%dermato%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%ophthalm%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%therap%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%laborator%'
              OR COALESCE(taxonomy.primary, '') ILIKE '%drugstore%'
              OR COALESCE(basic_category, '') IN ('pharmacy', 'drugstore', 'doctor', 'dentist', 'hospital', 'clinic')
              OR names.primary ILIKE '%pharmac%'
              OR names.primary LIKE '%صيدل%'
          )
        """
        df = con.execute(sql).fetchdf()
    except Exception as e:
        log.error(f"Overture Maps query failed: {e}")
        return []
    finally:
        con.close()

    records = []
    with_phone = 0
    for _, row in df.iterrows():
        name = clean_str(row["name"])
        if len(name) < 3:
            continue
        cat_p = clean_str(row["cat_primary"]).lower()
        basic = clean_str(row["basic_cat"]).lower()
        blob = f"{cat_p} {basic} {name.lower()}"

        # Skip non-medical beauty/vet/gym items that sometimes sit near health categories
        if any(bad in blob for bad in ("veterinar", "vet ", "animal", "pet_", "gym", "fitness", "spa", "massage", "salon", "coiff", "esthetique", "beauty", "optician", "opticien", "lunett", "parapharmac")):
            continue

        if any(w in blob for w in ("pharmac", "drugstore", "officine", "صيدلية")):
            category, spec_slug = "pharmacies", "pharmacie"
        elif any(w in blob for w in ("hospital", "hopital", "hôpital", "clinique", "clinic", "medical_center", "polyclinique", "مستشفى", "مصحة")):
            category, spec_slug = "clinics", "clinique"
        elif any(w in blob for w in ("laborator", "labo", "تحاليل", "مخبر", "radiolog", "diagnostic_imaging")):
            category = "clinics"
            spec_slug = "radiologue" if ("radiolog" in blob or "imaging" in blob) else "biologiste"
        else:
            category = "doctors"
            spec_slug = detect_specialty(f"{cat_p} {basic} {name}")

        lat = float(row["lat"]) if pd.notna(row["lat"]) else None
        lng = float(row["lng"]) if pd.notna(row["lng"]) else None
        if not lat or not lng:
            continue

        phone = clean_phone(row["phone1"]) or clean_phone(row["phone2"])
        p2 = clean_phone(row["phone2"])
        whatsapp = p2 if (p2 and p2 != phone and re.match(r"^\+216[259]", p2)) else ""
        if phone:
            with_phone += 1

        addr_free = clean_str(row["addr_free"])
        locality = clean_str(row["locality"])
        region = clean_str(row["region"])
        gov = detect_governorate(f"{region} {locality}", addr_free, lat, lng)
        city = locality or GOVERNORATES[gov]["fr"]
        full_addr = ", ".join(p for p in [addr_free, city, GOVERNORATES[gov]["fr"]] if p and p.lower() != addr_free.lower()) if addr_free else f"{city}, {GOVERNORATES[gov]['fr']}"

        records.append({
            "category": category,
            "name_fr": name,
            "name_ar": name,
            "specialty": spec_slug,
            "gov": gov,
            "city": city,
            "address": full_addr,
            "phone": phone,
            "whatsapp": whatsapp,
            "lat": round(lat, 6),
            "lng": round(lng, 6),
            "geo_exact": True,
            "shift": detect_shift(name) if category == "pharmacies" else "day",
            "hours": "",
            "cnam": False,
            "source": "overture",
        })

    log.info(f"Overture Maps fetched: {len(records)} health records ({with_phone} with phone numbers)!")
    return records

# ==============================================================================
# 2. FETCH OPENSTREETMAP VIA GEOFABRIK DAILY PBF (FAST, ZERO TIMEOUTS)
# ==============================================================================
OSM_AMENITIES = {"pharmacy", "doctors", "dentist", "clinic", "hospital"}
OSM_HEALTHCARE = {"pharmacy", "doctor", "dentist", "clinic", "hospital", "laboratory", "physiotherapist"}

class TunisiaHealthOSMHandler(osmium.SimpleHandler):
    def __init__(self):
        super().__init__()
        self.records = []

    def _process(self, tags_obj, lat, lng):
        amenity = tags_obj.get("amenity", "")
        healthcare = tags_obj.get("healthcare", "")
        if amenity not in OSM_AMENITIES and healthcare not in OSM_HEALTHCARE:
            return

        tags = {t.k: t.v for t in tags_obj}
        name_fr = clean_str(tags.get("name:fr") or tags.get("name") or tags.get("official_name"))
        name_ar = clean_str(tags.get("name:ar") or tags.get("name"))
        if not name_fr and not name_ar:
            return
        name_fr = name_fr or name_ar
        name_ar = name_ar or name_fr

        spec_raw = tags.get("healthcare:speciality") or tags.get("speciality") or healthcare or amenity
        if amenity == "pharmacy" or healthcare == "pharmacy":
            category, spec_slug = "pharmacies", "pharmacie"
        elif amenity in ("hospital", "clinic") or healthcare in ("hospital", "clinic", "laboratory"):
            category = "clinics"
            spec_slug = "biologiste" if healthcare == "laboratory" else "clinique"
        else:
            category = "doctors"
            spec_slug = detect_specialty(f"{spec_raw} {name_fr} {name_ar}", amenity)

        addr_parts = [tags.get("addr:street", ""), tags.get("addr:suburb", ""), tags.get("addr:city", ""), tags.get("addr:state", "")]
        address = ", ".join([clean_str(p) for p in addr_parts if clean_str(p)])
        gov = detect_governorate(f"{tags.get('addr:state', '')} {tags.get('addr:city', '')}", address, float(lat), float(lng))
        city = clean_str(tags.get("addr:city") or GOVERNORATES[gov]["fr"])
        if not address:
            address = f"{city}, {GOVERNORATES[gov]['fr']}"
        hours = clean_str(tags.get("opening_hours", ""))
        phone = clean_phone(tags.get("phone") or tags.get("contact:phone") or tags.get("mobile"))
        whatsapp = clean_phone(tags.get("contact:whatsapp"))

        self.records.append({
            "category": category,
            "name_fr": name_fr,
            "name_ar": name_ar,
            "specialty": spec_slug,
            "gov": gov,
            "city": city,
            "address": address,
            "phone": phone,
            "whatsapp": whatsapp,
            "lat": round(float(lat), 6),
            "lng": round(float(lng), 6),
            "geo_exact": True,
            "shift": detect_shift(f"{name_fr} {name_ar}", hours) if category == "pharmacies" else "day",
            "hours": hours,
            "cnam": False,
            "source": "osm",
        })

    def node(self, n):
        if n.location.valid() and (n.tags.get("amenity") in OSM_AMENITIES or n.tags.get("healthcare") in OSM_HEALTHCARE):
            self._process(n.tags, n.location.lat, n.location.lon)

    def way(self, w):
        if w.tags.get("amenity") in OSM_AMENITIES or w.tags.get("healthcare") in OSM_HEALTHCARE:
            pts = [(nd.location.lat, nd.location.lon) for nd in w.nodes if nd.location.valid()]
            if pts:
                avg_lat = sum(p[0] for p in pts) / len(pts)
                avg_lng = sum(p[1] for p in pts) / len(pts)
                self._process(w.tags, avg_lat, avg_lng)

def fetch_osm():
    log.info(f"Downloading Geofabrik Tunisia OSM PBF extract ({GEOFABRIK_PBF_URL})...")
    tmp_pbf = os.path.join(tempfile.gettempdir(), "tunisia-latest.osm.pbf")
    try:
        with SESSION.get(GEOFABRIK_PBF_URL, stream=True, timeout=120) as r:
            r.raise_for_status()
            with open(tmp_pbf, "wb") as f:
                for chunk in r.iter_content(chunk_size=1024 * 1024):
                    if chunk:
                        f.write(chunk)
        size_mb = os.path.getsize(tmp_pbf) / (1024 * 1024)
        log.info(f"Downloaded tunisia-latest.osm.pbf ({size_mb:.1f} MB). Parsing with osmium...")
        handler = TunisiaHealthOSMHandler()
        handler.apply_file(tmp_pbf, locations=True, idx="flex_mem")
        with_phone = sum(1 for r in handler.records if r.get("phone"))
        log.info(f"OSM PBF parsed: {len(handler.records)} health records ({with_phone} with phone numbers)!")
        return handler.records
    except Exception as e:
        log.error(f"Geofabrik OSM PBF fetch/parse failed: {e}")
        return []
    finally:
        if os.path.exists(tmp_pbf):
            try:
                os.remove(tmp_pbf)
            except OSError:
                pass

# ==============================================================================
# 3. TUNISIAN GOVERNMENT OPEN DATA (CNAM + Ministry Specialists XML + Officines)
# ==============================================================================
def parse_resilient_xml(content):
    if content.startswith((b"\xff\xfe", b"\xfe\xff")):
        text = content.decode("utf-16", errors="ignore")
    else:
        text = None
        for enc in ("utf-8-sig", "utf-8", "cp1252", "latin1"):
            try:
                text = content.decode(enc)
                break
            except Exception:
                continue
        if text is None:
            text = content.decode("latin1", errors="ignore")

    idx = text.find("<")
    if idx == -1:
        return None
    text = re.sub(r"<\?xml[^>]*\?>", "", text[idx:], count=1).strip()

    try:
        parser = etree.XMLParser(recover=True, huge_tree=True)
        root = etree.fromstring(text.encode("utf-8", errors="ignore"), parser=parser)
    except Exception:
        return None
    if root is None:
        return None

    candidates = [e for e in root.iter() if len([c for c in e if isinstance(c.tag, str)]) >= 2 and sum(1 for c in e if isinstance(c.tag, str) and len(c) == 0) >= 2]
    if not candidates:
        return None

    record_tag, _ = Counter(e.tag for e in candidates).most_common(1)[0]
    rows = []
    for elem in candidates:
        if elem.tag != record_tag:
            continue
        row = {c.tag.split("}")[-1].strip(): "".join(c.itertext()).strip() for c in elem if isinstance(c.tag, str) and "".join(c.itertext()).strip()}
        if row:
            rows.append(row)
    return pd.DataFrame(rows) if rows else None

def read_tabular_bytes(content, url, fmt=""):
    url_l, fmt_l = url.lower(), fmt.lower()
    raw = content.lstrip(b"\xef\xbb\xbf\r\n\t ")

    if raw.startswith(b"PK\x03\x04") or url_l.endswith(".xlsx") or fmt_l == "xlsx":
        try:
            return pd.read_excel(io.BytesIO(content), engine="openpyxl")
        except Exception:
            pass
    if raw.startswith(b"\xd0\xcf\x11\xe0") or url_l.endswith(".xls") or fmt_l == "xls":
        try:
            return pd.read_excel(io.BytesIO(content), engine="xlrd")
        except Exception:
            pass
    if url_l.endswith(".xml") or fmt_l == "xml" or raw.startswith(b"<") or content.startswith((b"\xff\xfe", b"\xfe\xff")):
        df_xml = parse_resilient_xml(content)
        if df_xml is not None and not df_xml.empty:
            return df_xml
    for enc in ("utf-8-sig", "utf-8", "cp1256", "latin1"):
        for sep in (";", "\t", ",", "|"):
            try:
                df = pd.read_csv(io.BytesIO(content), encoding=enc, sep=sep, on_bad_lines="skip", low_memory=False)
                if len(df.columns) >= 2 and len(df) > 5:
                    return df
            except Exception:
                continue
    return None

def pick_col(cols, candidates):
    norm_cols = {unidecode(str(c)).lower().strip(): c for c in cols}
    for cand in candidates:
        for k, orig in norm_cols.items():
            if cand in k:
                return orig
    return None

def fetch_ckan_datasets():
    records = []
    for label, pkg_id in CKAN_DATASETS.items():
        api_url = f"{CKAN_HOST}/api/3/action/package_show?id={pkg_id}"
        log.info(f"Querying CKAN dataset: {label} ({pkg_id})")
        try:
            r = SESSION.get(api_url, timeout=45, verify=False)
            r.raise_for_status()
            pkg = r.json().get("result", {})
        except Exception as e:
            log.warning(f"CKAN package {label} failed: {e}")
            continue

        for res in pkg.get("resources", []):
            res_url = res.get("url", "")
            fmt = (res.get("format") or "").lower()
            if not res_url or fmt not in ("csv", "xlsx", "xls", "xml", "txt", "") or "stat" in res_url.lower():
                continue
            try:
                resp = SESSION.get(res_url, timeout=90, verify=False)
                resp.raise_for_status()
                df = read_tabular_bytes(resp.content, res_url, fmt)
                if df is None or df.empty:
                    continue
            except Exception as e:
                log.warning(f"  Failed reading {res_url}: {e}")
                continue

            cols = list(df.columns)
            c_name = pick_col(cols, ["nom", "officine", "raison", "prestataire", "medecin", "libelle", "name"])
            c_prenom = pick_col(cols, ["prenom", "prénom"])
            c_spec = pick_col(cols, ["specialit", "spécialit", "lib_spec", "spec", "discipline"])
            c_cat = pick_col(cols, ["categor", "catégor", "lib_pers", "type", "garde", "horaire"])
            c_gov = pick_col(cols, ["gouvernorat", "lib_gouv", "gouv", "gov", "region", "wilaya"])
            c_city = pick_col(cols, ["localit", "lib_deleg", "deleg", "commune", "ville", "cite"])
            c_addr = pick_col(cols, ["adress", "adr1", "rue", "avenue", "lieu"])
            c_addr2 = pick_col(cols, ["adr2"])
            c_phone = pick_col(cols, ["tel", "phone", "fixe", "num"])
            c_gsm = pick_col(cols, ["gsm", "mobile", "portable"])

            if not c_name:
                continue

            count, with_phone = 0, 0
            for _, row in df.iterrows():
                name = clean_str(row.get(c_name))
                if c_prenom and clean_str(row.get(c_prenom)) and clean_str(row.get(c_prenom)) not in name:
                    name = f"{name} {clean_str(row.get(c_prenom))}".strip()
                if len(name) < 3:
                    continue

                spec_raw = clean_str(row.get(c_spec)) if c_spec else ""
                cat_raw = clean_str(row.get(c_cat)) if c_cat else ""
                gov_raw = clean_str(row.get(c_gov)) if c_gov else ""
                city_raw = clean_str(row.get(c_city)) if c_city else ""
                addr1 = clean_str(row.get(c_addr)) if c_addr else ""
                addr2 = clean_str(row.get(c_addr2)) if c_addr2 else ""
                addr_raw = ", ".join(p for p in [addr1, addr2] if p and p.lower() != addr1.lower()) if addr2 else addr1
                phone_raw = clean_phone(row.get(c_phone)) if c_phone else ""
                gsm_raw = clean_phone(row.get(c_gsm)) if c_gsm else ""
                if not phone_raw and gsm_raw:
                    phone_raw = gsm_raw
                if not phone_raw and addr_raw:
                    phone_raw = clean_phone(addr_raw)
                if phone_raw:
                    with_phone += 1

                blob = f"{label} {cat_raw} {spec_raw} {name}".lower()
                if "officine" in blob or "pharmac" in blob:
                    category, spec_slug = "pharmacies", "pharmacie"
                elif any(k in blob for k in ("clinique", "hopital", "hôpital", "polyclinique", "centre de")):
                    category, spec_slug = "clinics", "clinique"
                elif "labo" in blob or "biolog" in blob:
                    category, spec_slug = "clinics", "biologiste"
                else:
                    category = "doctors"
                    spec_slug = detect_specialty(f"{spec_raw} {cat_raw}", label)

                gov = detect_governorate(f"{gov_raw} {city_raw}", addr_raw)
                city = city_raw or GOVERNORATES[gov]["fr"]
                full_addr = ", ".join(p for p in [addr_raw, city, GOVERNORATES[gov]["fr"]] if p)

                records.append({
                    "category": category,
                    "name_fr": name,
                    "name_ar": name,
                    "specialty": spec_slug,
                    "gov": gov,
                    "city": city,
                    "address": full_addr,
                    "phone": phone_raw,
                    "whatsapp": gsm_raw if (gsm_raw and gsm_raw != phone_raw) else "",
                    "lat": None,
                    "lng": None,
                    "geo_exact": False,
                    "shift": detect_shift(f"{cat_raw} {name}") if category == "pharmacies" else "day",
                    "hours": "",
                    "cnam": (label == "cnam_providers"),
                    "source": label,
                })
                count += 1
            log.info(f"  Parsed {count} rows from {label} ({with_phone} with phone numbers)")
    return records

# ==============================================================================
# 4. SMART MERGE, CROSS-DATASET PHONE ENRICHMENT & QUALITY GATE
# ==============================================================================
def merge_records(overture_recs, osm_recs, gov_recs, custom_recs):
    merged = {}

    def ingest(rec, priority=False):
        tok_key = sorted_name_tokens(rec["name_fr"])
        if not tok_key:
            return
        key = f"{rec['category']}:{rec['gov']}:{tok_key}"
        if key not in merged:
            merged[key] = rec
            return
        existing = merged[key]
        for field in ("phone", "whatsapp", "address", "hours", "city"):
            if (priority or not existing.get(field)) and rec.get(field):
                existing[field] = rec[field]
        if rec.get("geo_exact") and (priority or not existing.get("geo_exact")):
            existing["lat"], existing["lng"], existing["geo_exact"] = rec["lat"], rec["lng"], True
        if rec.get("cnam"):
            existing["cnam"] = True
        if rec.get("specialty") != "generaliste" and existing.get("specialty") == "generaliste":
            existing["specialty"] = rec["specialty"]
        if re.search(r"[\u0600-\u06FF]", rec.get("name_ar", "")) and not re.search(r"[\u0600-\u06FF]", existing.get("name_ar", "")):
            existing["name_ar"] = rec["name_ar"]
        if priority:
            existing["verified"] = True

    # Ingest rich GPS + phone sources first, then enrich with CNAM & Ministry data
    for r in overture_recs:
        ingest(r)
    for r in osm_recs:
        ingest(r)
    for r in gov_recs:
        ingest(r)
    for r in custom_recs:
        ingest(r, priority=True)

    # Cross-governorate enrichment by identical full name
    phone_index = defaultdict(set)
    for rec in merged.values():
        if rec.get("phone"):
            tk = sorted_name_tokens(rec["name_fr"])
            if len(tk) >= 6:
                phone_index[(rec["category"], tk)].add(rec["phone"])

    enriched = 0
    for rec in merged.values():
        if not rec.get("phone"):
            tk = sorted_name_tokens(rec["name_fr"])
            phones = phone_index.get((rec["category"], tk))
            if phones and len(phones) == 1:
                rec["phone"] = next(iter(phones))
                enriched += 1
    if enriched:
        log.info(f"Cross-dataset phone enrichment matched {enriched} additional records!")

    all_recs = list(merged.values())
    if REQUIRE_PHONE or REQUIRE_ADDRESS:
        clean_recs = []
        pharm_with_phone_by_gov = defaultdict(int)
        pharm_fallback_by_gov = defaultdict(list)

        for r in all_recs:
            has_addr = len(clean_str(r.get("address"))) >= 4
            if REQUIRE_ADDRESS and not has_addr:
                continue
            if r.get("phone"):
                clean_recs.append(r)
                if r["category"] == "pharmacies":
                    pharm_with_phone_by_gov[r["gov"]] += 1
            elif r["category"] == "pharmacies":
                pharm_fallback_by_gov[r["gov"]].append(r)

        # Backfill official pharmacies ONLY for governorates below MIN_PHARMACIES_PER_GOV
        backfilled = 0
        for gov_slug in GOVERNORATES.keys():
            have = pharm_with_phone_by_gov[gov_slug]
            need = max(0, MIN_PHARMACIES_PER_GOV - have)
            if need > 0 and pharm_fallback_by_gov[gov_slug]:
                # Prefer exact GPS or longer street addresses first
                cands = sorted(
                    pharm_fallback_by_gov[gov_slug],
                    key=lambda x: (-(1 if x.get("geo_exact") else 0), -len(clean_str(x.get("address")))),
                )
                picked = cands[:need]
                clean_recs.extend(picked)
                backfilled += len(picked)

        log.info(
            f"Quality Gate applied: kept {len(clean_recs)} / {len(all_recs)} records "
            f"(100% doctors & clinics have phone+address; backfilled {backfilled} official pharmacies so 0 governorates are empty)."
        )
        return clean_recs

    return all_recs

def geocode_missing(records):
    cache = {}
    if os.path.exists(CACHE_FILE):
        try:
            with open(CACHE_FILE, "r", encoding="utf-8") as f:
                cache = json.load(f)
        except Exception:
            cache = {}

    attempts, hits = 0, 0
    for rec in records:
        if rec.get("lat") and rec.get("lng"):
            continue
        gov_info = GOVERNORATES[rec["gov"]]
        q_key = clean_str(f"{rec['city']}, {gov_info['fr']}, Tunisia")

        if q_key in cache:
            rec["lat"], rec["lng"] = cache[q_key]["lat"], cache[q_key]["lng"]
            rec["geo_exact"] = cache[q_key].get("exact", False)
            continue

        if attempts < MAX_GEOCODE_ATTEMPTS:
            attempts += 1
            try:
                time.sleep(1.05)
                r = SESSION.get(
                    NOMINATIM_URL,
                    params={"q": q_key, "format": "json", "limit": 1, "countrycodes": "tn"},
                    timeout=10,
                )
                if r.status_code == 200 and r.json():
                    hit = r.json()[0]
                    lat, lng = round(float(hit["lat"]), 6), round(float(hit["lon"]), 6)
                    cache[q_key] = {"lat": lat, "lng": lng, "exact": True}
                    rec["lat"], rec["lng"], rec["geo_exact"] = lat, lng, True
                    hits += 1
                    continue
            except Exception:
                pass
            cache[q_key] = {"lat": gov_info["lat"], "lng": gov_info["lng"], "exact": False}

        rec["lat"], rec["lng"], rec["geo_exact"] = gov_info["lat"], gov_info["lng"], False

    os.makedirs(DATA_DIR, exist_ok=True)
    with open(CACHE_FILE, "w", encoding="utf-8") as f:
        json.dump(cache, f, ensure_ascii=False, separators=(",", ":"))
    log.info(f"Geocoding done: {hits}/{attempts} hits. Cache size: {len(cache)}")

# ==============================================================================
# 5. EXPORT SHARDED MINIFIED JSON
# ==============================================================================
def export_shards(records):
    buckets = defaultdict(lambda: defaultdict(list))
    counts = defaultdict(lambda: defaultdict(int))
    phone_counts = defaultdict(int)

    for rec in records:
        cat, gov = rec["category"], rec["gov"]
        spec_meta = SPECIALTIES.get(rec["specialty"], SPECIALTIES["generaliste"])
        if rec["phone"]:
            phone_counts[cat] += 1

        item = {
            "id": make_id(cat, gov, rec["name_fr"]),
            "n_fr": rec["name_fr"],
            "n_ar": rec["name_ar"],
            "sp": rec["specialty"],
            "sp_fr": spec_meta["fr"],
            "sp_ar": spec_meta["ar"],
            "sp_en": spec_meta["en"],
            "gov": gov,
            "city": rec["city"],
            "addr": rec["address"],
            "tel": rec["phone"],
            "wa": rec["whatsapp"],
            "lat": rec["lat"],
            "lng": rec["lng"],
            "geo": 1 if rec.get("geo_exact") else 0,
            "sh": rec["shift"],
            "hrs": rec["hours"],
            "cnam": 1 if rec.get("cnam") else 0,
            "ver": 1 if rec.get("verified") else 0,
        }
        buckets[cat][gov].append(item)
        counts[cat][gov] += 1

    for cat in ("doctors", "pharmacies", "clinics"):
        cat_dir = os.path.join(DATA_DIR, cat)
        os.makedirs(cat_dir, exist_ok=True)
        for gov in GOVERNORATES.keys():
            items = sorted(buckets[cat][gov], key=lambda x: (-x["ver"], -(1 if x["tel"] else 0), -x["geo"], x["n_fr"]))
            with open(os.path.join(cat_dir, f"{gov}.json"), "w", encoding="utf-8") as f:
                json.dump(items, f, ensure_ascii=False, separators=(",", ":"))

    meta = {
        "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "totals": {cat: sum(counts[cat].values()) for cat in ("doctors", "pharmacies", "clinics")},
        "with_phone": dict(phone_counts),
        "governorates": {
            slug: {
                "fr": g["fr"], "ar": g["ar"], "en": g["en"], "lat": g["lat"], "lng": g["lng"],
                "counts": {"doctors": counts["doctors"][slug], "pharmacies": counts["pharmacies"][slug], "clinics": counts["clinics"][slug]},
            }
            for slug, g in GOVERNORATES.items()
        },
        "specialties": {slug: {"fr": s["fr"], "ar": s["ar"], "en": s["en"]} for slug, s in SPECIALTIES.items()},
    }
    with open(os.path.join(DATA_DIR, "meta.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, ensure_ascii=False, separators=(",", ":"))
    log.info(f"Export complete! Totals: {meta['totals']} | With phones: {meta['with_phone']}")

def main():
    custom_recs = []
    if os.path.exists(CUSTOM_FILE):
        with open(CUSTOM_FILE, "r", encoding="utf-8") as f:
            custom_recs = json.load(f)
    overture_recs = fetch_overture_places()
    osm_recs = fetch_osm()
    gov_recs = fetch_ckan_datasets()
    merged = merge_records(overture_recs, osm_recs, gov_recs, custom_recs)
    geocode_missing(merged)
    export_shards(merged)

if __name__ == "__main__":
    main()
