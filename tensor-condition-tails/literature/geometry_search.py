"""Checks for fourth-order cases and algebraic geometry papers."""
from search_catalogues import run, sleep, arxiv, zenodo
from recheck import datacite


if __name__ == "__main__":
    for q in ('"Segre" AND "nondefectivity"', '"Segre" AND "identifiability"',
              '"tensor rank" AND "generic" AND "secant"', '"Terracini" AND "nondefectivity"'):
        run("https://zenodo.org/api/records", {"q": q, "size": 25, "sort": "mostrecent"}, zenodo)
        sleep(0.6)
        run("https://api.datacite.org/dois", {"query": q, "page[size]": 50}, datacite)
        sleep(1)
    for q in ('all:Segre AND all:identifiability', 'all:"non-defectivity" AND all:"tensor"',
              'all:"rank decomposition" AND all:segre',
              'all:"CPD" AND all:"generic rank" AND all:identifiability',
              'all:"Abo" AND all:"Segre" AND all:secant'):
        run("https://export.arxiv.org/api/query",
            {"search_query": q, "max_results": 100, "sortBy": "submittedDate", "sortOrder": "descending"}, arxiv)
        sleep(3.5)
