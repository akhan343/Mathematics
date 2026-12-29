"""Additional checks for papers following Pullagurla v2, read-only metadata."""
from search_catalogues import read, record, run, openalex, zenodo, arxiv, sleep, json


def datacite(raw):
    r = json.loads(raw)
    return {"n": r["meta"]["total"], "titles": [
        [e["id"], e["attributes"]["titles"][0]["title"]] for e in r["data"]]}


def ss(raw):
    r = json.loads(raw)
    return {"n": len(r["data"]), "titles": [
        [e["citingPaper"].get("externalIds", {}), e["citingPaper"]["title"]] for e in r["data"]]}


def updates():
    for doi in ("10.5281/zenodo.25571838", "10.5281/zenodo.25571839", "10.5281/zenodo.25593538",
                "10.1007/s10208-022-09551-1", "10.1093/imanum/drz026"):
        if "zenodo" in doi:
            url = "https://zenodo.org/api/records/" + doi.rsplit(".", 1)[-1]
            try:
                r = json.loads(read(url))
                record(url, result=r["doi"], latest=r["links"].get("latest"), updated=r["modified"],
                       title=r["metadata"]["title"], version=r["metadata"].get("version"))
            except Exception as e:
                record(url, error=str(e))
            sleep(0.5)
        url = "https://api.openalex.org/works/https://doi.org/" + doi
        try:
            r = json.loads(read(url))
            record(url, result=r["id"], n=r["cited_by_count"])
            run("https://api.openalex.org/works", {"filter": "cites:" + r["id"].rsplit("/", 1)[-1],
                                                   "per_page": 200}, openalex)
        except Exception as e:
            record(url, error=str(e))
        sleep(0.8)
        run("https://api.semanticscholar.org/graph/v1/paper/DOI:" + doi + "/citations",
            {"fields": "title,externalIds", "limit": 100}, ss)
        sleep(1)
    for q in ('"25593538"', '"25571839"', '"infinite average condition number"', '"tensor rank" AND "condition number"',
              'creators.name:"Pullagurla" AND tensor', '"tangential variety" AND "Segre"'):
        run("https://api.datacite.org/dois", {"query": q, "page[size]": 50}, datacite)
        sleep(0.5)
        run("https://zenodo.org/api/records", {"q": q, "size": 25, "sort": "mostrecent"}, zenodo)
        sleep(0.9)
    for q in ('all:"average condition" AND all:tensor', 'all:"condition numbers" AND all:Terracini',
              'all:Terracini AND all:"condition number"', 'all:Segre AND all:nondefectivity',
              'all:Segre AND all:secant AND all:identifiable',
              'all:"tangential variety" AND all:"join" AND all:secant',
              'all:"tensor" AND all:"condition number" AND all:"tail"',
              'all:"Pullagurla" AND all:tensor'):
        run("https://export.arxiv.org/api/query",
            {"search_query": q, "max_results": 100, "sortBy": "submittedDate", "sortOrder": "descending"}, arxiv)
        sleep(3.5)


if __name__ == "__main__":
    updates()
