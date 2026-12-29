"""Metadata checks targeted to moment exponents and three-way formats."""
from search_catalogues import run, sleep, arxiv, hexagon, zenodo
from recheck import datacite

if __name__ == "__main__":
    for q in ("tensor condition", "CP decomposition", "tensor rank", "matrix pencil",
              "Segre", "identifiability", "tensor decomposition", "singular values"):
        run("https://hexagonmath.org/search", {"q": q, "per_page": 100}, hexagon)
        sleep(0.6)
    for q in ('"Terracini" AND "condition number"', '"matrix pencil" AND "tensor rank"',
              '"matrix pencils" AND "condition number"', '"tensor rank" AND "identifiability"',
              '"tensor rank decomposition" AND "condition"',
              '"condition number" AND "tensor" AND "tail"',
              '"Segre" AND "nondefectivity"'):
        run("https://zenodo.org/api/records", {"q": q, "size": 25, "sort": "mostrecent"}, zenodo)
        sleep(0.5)
        run("https://api.datacite.org/dois", {"query": q, "page[size]": 50}, datacite)
        sleep(0.5)
    for q in ('all:"tensor rank" AND all:"matrix pencil"', 'all:"tensor rank" AND all:"condition"',
              'all:"matrix pencil" AND all:"probability" AND all:"condition"',
              'all:"real spherical ensemble" AND all:"condition"',
              'all:"Segre varieties" AND all:nondefective',
              'all:"rank two" AND all:"condition number" AND all:tensor'):
        run("https://export.arxiv.org/api/query",
            {"search_query": q, "max_results": 100, "sortBy": "submittedDate", "sortOrder": "descending"}, arxiv)
        sleep(3.5)
