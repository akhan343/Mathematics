"""Bounded public, read-only metadata searches for the TR-05 literature log.

Run with Python 3.10+ from literature/. One JSON result per URL is
written to standard output, including HTTP failures. No login is needed.
Results and API limits can change. No repository or document is modified.
"""

from datetime import date
from html.parser import HTMLParser
import json
import re
import sys
from time import sleep
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from xml.etree import ElementTree as ET

REPO = "ajt60gaibb/OpenProblemsInNLA"
GH = f"https://api.github.com/repos/{REPO}/"
KEYS = re.compile(
    r"\btr[-_ ]?0?5\b|op[-_ ]?0*125\b|\btr[-_ ]?0?6\b|vannieuwenhoven"
    r"|infinite mean|angular condition|\btensor (?:rank|format|decomposition|condition)|"
    r"geometric condition|canonical polyadic|terracini|identifiable tensor", re.I
)


def record(url, **metadata):
    print(json.dumps(dict(date=str(date.today()), url=url, **metadata), ensure_ascii=False), flush=True)


def read(url):
    req = Request(url, headers={"User-Agent": "TR05-literature-audit/1.0 (public mathematical metadata)"})
    with urlopen(req, timeout=35) as response:
        return response.read().decode("utf-8")


class HexHTML(HTMLParser):
    def __init__(self):
        super().__init__()
        self.works = []
        self.count = []
        self.keep = False
        self.href = ""
        self.title = ""

    def handle_starttag(self, tag, attrs):
        if tag == "h3":
            self.keep = True
            self.href = self.title = ""
        if tag == "a" and self.keep:
            self.href = dict(attrs).get("href", "")

    def handle_endtag(self, tag):
        if tag == "h3" and self.keep:
            self.works.append([self.href, self.title.strip()])
            self.keep = False

    def handle_data(self, data):
        if self.keep:
            self.title += data
        if len(self.count) < 60 and len(data) < 70 and data.strip():
            self.count.append(data.strip())


def hexagon(raw):
    html = HexHTML()
    html.feed(raw)
    desc = " ".join(html.count)
    count = re.search(r"Matching works\s+([0-9,]+)\s+works?", desc)
    if not count and not html.works:
        raise ValueError("unrecognized page " + desc[:180])
    return {"n": count[1] if count else None, "titles": html.works}


def zenodo(raw):
    hits = json.loads(raw)["hits"]
    return {"n": hits["total"], "titles": [[h["id"], h["metadata"]["title"]] for h in hits["hits"]]}


def arxiv(raw):
    root = ET.fromstring(raw)
    return {"n": root.findtext("{*}totalResults"),
            "titles": [[e.findtext("{*}id"), e.findtext("{*}title")] for e in root.findall("{*}entry")]}


def openalex(raw):
    r = json.loads(raw)
    return {"n": r["meta"]["count"], "titles": [[e["doi"] or e["id"], e["title"]] for e in r["results"]]}


def run(base, query, parser):
    url = base + "?" + urlencode(query)
    try:
        record(url, **parser(read(url)))
    except Exception as e:
        record(url, error=str(e))


def github():
    for endpoint in ("issues", "issues/comments", "pulls/comments", "forks"):
        for page in range(1, 51):
            params = {"per_page": 100, "page": page}
            if endpoint == "issues":
                params["state"] = "all"
            url = GH + endpoint + "?" + urlencode(params)
            try:
                items = json.loads(read(url))
                if endpoint == "forks":
                    record(url, n=len(items), names=[v["full_name"] for v in items])
                else:
                    hits = []
                    for v in items:
                        desc = (v.get("title") or "") + " " + (v.get("body") or "")
                        matches = {m.group(0) for m in KEYS.finditer(desc)}
                        if matches:
                            hits.append([v["html_url"], v.get("title"), sorted(matches)])
                    record(url, n=len(items), prs=sum("pull_request" in i for i in items), matches=hits)
                if len(items) < 100:
                    break
            except Exception as e:
                record(url, error=str(e))
                break
            sleep(0.5)


def search(source):
    if source == "github":
        github()
    if source == "hexagon":
        for q in ("TR-05", "TR05", "OP-00125", "infinite mean", "condition number",
                  "tensor rank decomposition", "canonical polyadic", "identifiable tensor",
                  "Vannieuwenhoven", "Terracini", "tangential variety", "secant varieties"):
            run("https://hexagonmath.org/search", {"q": q, "per_page": 100}, hexagon)
            sleep(0.6)
    if source == "zenodo":
        for q in ('"TR-05" AND tensor', '"OP-00125"', '"infinite mean" AND tensor',
                  '"tensor rank" AND "condition number"', '"tensor decomposition" AND "condition number"'):
            run("https://zenodo.org/api/records", {"q": q, "size": 25}, zenodo)
            sleep(0.8)
    if source == "arxiv":
        for q in ('all:"tensor rank" AND all:"condition number"', 'all:"tensor decomposition" AND all:"condition number"',
                  'all:"tangential variety" AND all:"secant variety" AND all:Segre',
                  'all:"identifiability" AND all:"Segre"'):
            run("https://export.arxiv.org/api/query",
                {"search_query": q, "max_results": 100, "sortBy": "submittedDate", "sortOrder": "descending"}, arxiv)
            sleep(3.5)
    if source == "openalex":
        doi = "https://doi.org/10.1007/s10208-022-09551-1"
        url = "https://api.openalex.org/works/" + doi
        try:
            r = json.loads(read(url))
            record(url, work=r["id"], n=r["cited_by_count"])
            run("https://api.openalex.org/works", {"filter": "cites:" + r["id"].rsplit("/", 1)[-1],
                                                   "per_page": 200}, openalex)
        except Exception as e:
            record(url, error=str(e))


if __name__ == "__main__":
    for name in sys.argv[1:] or ("hexagon", "zenodo", "arxiv", "openalex", "github"):
        search(name)
