#!/usr/bin/env python3
"""Per SPARQL-endpoint: CreativeWork -> IIIF Presentation 3 manifest -> volgorde van afbeeldingen.
 
Er komt per endpoint een CSV en een Turtle-bestand (.ttl). De bestandsnaam komt uit 'bestand' in de
config, of anders uit 'naam'. In de Turtle staat per afbeelding: <baseURL> schema:position volgnummer.
 
Werking per CreativeWork:
- Is sdDatePublished gelijk aan de gecachete datum, dan wordt het manifest niet opgevraagd.
- Anders vraagt het script met ETag / Last-Modified of het manifest is gewijzigd (304 = ongewijzigd).
- Elk manifest wordt één dag per week zonder datumcontrole gecontroleerd (wekelijkse spreiding).
- Manifesten zonder validators worden pas na max_leeftijd_dagen opnieuw opgehaald.
 
Gebruik:  python iiif_volgorde.py config.yaml uitvoer/
Vereist:  pip install requests pyyaml
"""
import csv
import hashlib
import json
import re
import sys
import threading
import time
import unicodedata
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import date, timedelta
from pathlib import Path
 
import requests
import yaml
 
# Verhogen als canvases_in_volgorde verandert; dan wordt de hele cache ververst.
CACHE_VERSIE = 1
 
# ORDER BY is nodig zodat de paging stabiel is.
QUERY = """
PREFIX schema: <https://schema.org/>
SELECT ?cw ?identifier ?naam ?manifest ?datum WHERE {
  ?cw a schema:CreativeWork ;
      schema:associatedMedia ?manifest .
  ?manifest schema:encodingFormat ?fmt .
  FILTER(CONTAINS(STR(?fmt), "iiif.io/api/presentation/3"))
  OPTIONAL { ?cw schema:identifier ?identifier }
  OPTIONAL { ?cw schema:name ?naam }
  OPTIONAL { ?cw schema:sdDatePublished ?datum }
}
ORDER BY ?cw ?manifest
"""
 
PAGE = 1000
HEADERS = {"Accept": "application/ld+json, application/json;q=0.9"}
FIELDS = ["endpoint", "creativework", "manifest", "volgnummer", "baseURL", "status", "bron"]
 
_lokaal = threading.local()
 
 
def sessie():
    """requests.Session is niet gegarandeerd thread-safe: één sessie per thread."""
    if not hasattr(_lokaal, "s"):
        _lokaal.s = requests.Session()
        _lokaal.s.headers.update(HEADERS)
    return _lokaal.s
 
 
def sparql_rijen(endpoint, session):
    """Haalt alle rijen op, pagina voor pagina."""
    offset = 0
    while True:
        q = f"{QUERY}\nLIMIT {PAGE} OFFSET {offset}"
        r = session.post(endpoint, data={"query": q},
                         headers={"Accept": "application/sparql-results+json"},
                         timeout=120)
        r.raise_for_status()
        rijen = r.json()["results"]["bindings"]
        yield from rijen
        if len(rijen) < PAGE:
            break
        offset += PAGE
 
 
def label(obj):
    """IIIF-labels zijn taalmappen: {"nl": ["tekst"]} of {"none": ["tekst"]}."""
    lbl = obj.get("label", "")
    if isinstance(lbl, dict):
        for waarden in lbl.values():
            if isinstance(waarden, list) and waarden:
                return str(waarden[0])
        return ""
    return str(lbl)
 
 
def canvases_in_volgorde(manifest):
    """Canvases in de volgorde van het manifest (IIIF 3, met fallback naar IIIF 2)."""
    canvases = manifest.get("items")
    if canvases is None:  # IIIF Presentation 2
        canvases = [c for seq in manifest.get("sequences", []) for c in seq.get("canvases", [])]
 
    resultaat = []
    for nr, canvas in enumerate(canvases, start=1):
        afbeelding = None
        try:  # v3: canvas -> AnnotationPage -> Annotation -> body
            afbeelding = canvas["items"][0]["items"][0]["body"]["id"]
        except (KeyError, IndexError, TypeError):
            try:  # v2: canvas -> images[0] -> resource
                afbeelding = canvas["images"][0]["resource"]["@id"]
            except (KeyError, IndexError, TypeError):
                pass
        resultaat.append({"volgnummer": nr, "canvas_label": label(canvas),
                          "canvas_id": canvas.get("id"), "afbeelding": afbeelding})
    return resultaat
 
 
def baseurl(afbeelding):
    """IIIF-image-basis-URL: de afbeeldings-URL zonder /full/{size}/{rotation}/{quality}.{format}."""
    if not afbeelding:
        return ""
    return re.sub(r"/full/[^/]+/[^/]+/[^/]+$", "", afbeelding)
 
 
IRI_PATROON = re.compile(r"https?://[^\s<>\"{}|\\^`]+")
 
 
def ttl_regel(basis_url, volgnummer):
    """Eén Turtle-triple: <afbeelding> schema:position volgnummer ."""
    return f"<{basis_url}> <https://schema.org/position> {volgnummer} .\n"
 
 
def hoort_bij_sweep(url):
    """True voor het deel van de manifesten dat vandaag zonder datumcontrole wordt gecontroleerd."""
    getal = int(hashlib.sha256(url.encode()).hexdigest(), 16)
    return getal % 7 == date.today().toordinal() % 7
 
 
def haal_canvases(url, session, cache_dir, max_dagen, datum=None, forceer=False):
    """Geeft (canvases, bron) terug. bron is 'cache', '304' of 'opgehaald'.
 
    forceer=True slaat de datumcontrole over (wekelijkse spreiding). De opgeslagen datum
    blijft wel de echte datum, zodat de datumcontrole de dag erna weer werkt.
    """
    pad = cache_dir / (hashlib.sha256(url.encode()).hexdigest() + ".json")
    vandaag = date.today()
 
    oud = None
    try:
        oud = json.loads(pad.read_text(encoding="utf-8"))
        if oud.get("versie") != CACHE_VERSIE:
            oud = None
    except (FileNotFoundError, json.JSONDecodeError):
        pass
 
    # Datum ongewijzigd: het object is niet veranderd, geen HTTP-verzoek nodig.
    if oud and datum and not forceer and oud.get("datum") == datum:
        return oud["canvases"], "cache"
 
    headers = {}
    if oud:
        if oud.get("etag"):
            headers["If-None-Match"] = oud["etag"]
        if oud.get("last_modified"):
            headers["If-Modified-Since"] = oud["last_modified"]
        if not headers:  # geen validators: alleen na max_dagen opnieuw ophalen
            if date.fromisoformat(oud["gecontroleerd"]) > vandaag - timedelta(days=max_dagen):
                return oud["canvases"], "cache"
 
    r = session.get(url, headers=headers, timeout=30)
    if r.status_code == 304:
        if not oud:
            raise ValueError("304 zonder cache-entry")
        oud["gecontroleerd"] = vandaag.isoformat()
        oud["datum"] = datum
        pad.write_text(json.dumps(oud), encoding="utf-8")
        return oud["canvases"], "304"
 
    r.raise_for_status()
    canvases = canvases_in_volgorde(r.json())
    pad.write_text(json.dumps({
        "versie": CACHE_VERSIE,
        "datum": datum,
        "etag": r.headers.get("ETag"),
        "last_modified": r.headers.get("Last-Modified"),
        "gecontroleerd": vandaag.isoformat(),
        "canvases": canvases,
    }), encoding="utf-8")
    return canvases, "opgehaald"
 
 
def verwerk(basis, cache_dir, max_dagen, pauze):
    """Verwerkt één CreativeWork. Draait in een worker-thread."""
    try:
        canvases, bron = haal_canvases(basis["manifest"], sessie(), cache_dir, max_dagen,
                                       datum=basis["datum"],
                                       forceer=hoort_bij_sweep(basis["manifest"]))
        status = "ok" if canvases else "manifest zonder afbeeldingen"
    except (requests.RequestException, ValueError) as e:
        canvases, bron, status = [], "fout", f"fout: {e}"
 
    if bron != "cache":  # alleen na echte HTTP-verzoeken pauzeren
        time.sleep(pauze)
    return basis, canvases, bron, status
 
 
def bestandsnaam(ep):
    """Bestandsnaam per endpoint: expliciet via 'bestand', anders afgeleid van 'naam'."""
    if ep.get("bestand"):
        return ep["bestand"]
    schoon = unicodedata.normalize("NFKD", ep["naam"]).encode("ascii", "ignore").decode()
    return re.sub(r"[^a-z0-9]+", "-", schoon.lower()).strip("-") or "endpoint"
 
 
def main(config_pad, uitvoer_map):
    config = yaml.safe_load(Path(config_pad).read_text(encoding="utf-8"))
    uit = Path(uitvoer_map)
    uit.mkdir(parents=True, exist_ok=True)
    cache_dir = Path(config.get("cache_map", "cache"))
    cache_dir.mkdir(parents=True, exist_ok=True)
    max_dagen = config.get("max_leeftijd_dagen", 7)
    pauze = config.get("pauze_seconden", 0.5)
    workers = config.get("workers", 2)
 
    namen = [bestandsnaam(ep) for ep in config["endpoints"]]
    if len(set(namen)) != len(namen):
        raise ValueError(f"Dubbele bestandsnamen in de config: {namen}")
 
    for ep, naam in zip(config["endpoints"], namen):
        tel = Counter()
        pad = uit / f"{naam}.csv"
        print(f"Endpoint: {ep['naam']} -> {pad}", file=sys.stderr)
 
        ttl_pad = pad.with_suffix(".ttl")
        with open(pad, "w", newline="", encoding="utf-8") as f, \
                open(ttl_pad, "w", encoding="utf-8") as t:
            writer = csv.DictWriter(f, fieldnames=FIELDS, extrasaction="ignore")
            writer.writeheader()
            try:
                rijen = list(sparql_rijen(ep["url"], sessie()))
            except requests.RequestException as e:
                writer.writerow({"endpoint": ep["naam"], "status": f"SPARQL-fout: {e}"})
                print(f"  SPARQL-fout: {e}", file=sys.stderr)
                continue
 
            alle = [{
                "endpoint": ep["naam"],
                "creativework": b["cw"]["value"],
                "identifier": b.get("identifier", {}).get("value", ""),
                "naam": b.get("naam", {}).get("value", ""),
                "manifest": b["manifest"]["value"],
                "datum": b.get("datum", {}).get("value"),
            } for b in rijen]
 
            with ThreadPoolExecutor(max_workers=workers) as pool:
                # pool.map behoudt de volgorde, dus de CSV blijft per CreativeWork in orde
                for basis, canvases, bron, status in pool.map(
                        lambda x: verwerk(x, cache_dir, max_dagen, pauze), alle):
                    tel[bron] += 1
                    if not canvases:
                        writer.writerow({**basis, "status": status, "bron": bron})
                    for c in canvases:
                        url = baseurl(c["afbeelding"])
                        writer.writerow({**basis,
                                         "volgnummer": c["volgnummer"],
                                         "baseURL": url,
                                         "status": status,
                                         "bron": bron})
                        if url and IRI_PATROON.fullmatch(url):
                            t.write(ttl_regel(url, c["volgnummer"]))
                        elif url:
                            tel["ongeldige_iri"] += 1
 
        print(f"  Manifesten: {tel['cache']} uit cache, {tel['304']} ongewijzigd (304), "
              f"{tel['opgehaald']} opnieuw opgehaald, {tel['fout']} fouten, "
              f"{tel['ongeldige_iri']} ongeldige IRI's", file=sys.stderr)
 
    print(f"Klaar: {uit}", file=sys.stderr)
 
 
if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
 
