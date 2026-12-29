"""Public metadata searches for open cases in three factors and quantitative tail estimates."""
from search_catalogues import run, sleep, arxiv, zenodo, hexagon, openalex
from recheck import datacite


if __name__ == "__main__":
    for q in ('"tensor" AND "Friedland" AND "generic rank"', '"Segre" AND "non-defectivity"',
              '"tensor" AND "Abo" AND "Peterson"', '"tensor" AND "generic identifiability"',
              '"tensor" AND "tangential variety"', '"tensor" AND "condition number" AND "moment"',
              '"tensor" AND "Terracini" AND "generic rank"'):
        run("https://zenodo.org/api/records", {"q": q, "size": 25, "sort": "mostrecent"}, zenodo)
        sleep(0.8)
        run("https://api.datacite.org/dois", {"query": q, "page[size]": 50}, datacite)
        sleep(1)
    for q in ('Friedland', 'generic rank', 'generic identifiability', 'canonical polyadic',
              'nondefectivity', 'secant varieties', 'tensor rank'):
        run("https://hexagonmath.org/search", {"q": q, "per_page": 100}, hexagon)
        sleep(0.8)
    for q in ('all:"generic rank" AND all:Segre', 'all:"generic identifiability" AND all:tensor',
              'all:"generic uniqueness" AND all:tensor', 'all:"Friedland" AND all:"tensor rank"',
              'all:"secant varieties" AND all:"Segre" AND all:nondefectivity',
              'all:Terracini AND all:moments AND all:tensor'):
        run("https://export.arxiv.org/api/query",
            {"search_query": q, "max_results": 100, "sortBy": "submittedDate", "sortOrder": "descending"}, arxiv)
        sleep(3.5)
    for q in ('"generic rank" AND "nondefectivity" AND "Segre"',
              '"Friedland" AND "generic rank" AND "three-way"',
              '"Terracini" AND "generic identifiability" AND "tensors"',
              '"condition number" AND "tensor decomposition" AND "survival function"'):
        run('https://api.openalex.org/works',
            {'search': q, 'sort': 'publication_date:desc', 'per_page': 100, 'select': 'id,doi,title'}, openalex)
        sleep(6)
