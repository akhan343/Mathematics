"""Repeat the dated public catalogue follow-up on expected condition numbers."""
from search_catalogues import run, sleep, openalex, zenodo, hexagon


if __name__ == "__main__":
    for q in ('"Gaussian identifiable tensors"',
              '"The average condition number of most tensor rank decomposition problems is infinite"',
              '"Terracini" AND "expected condition number"',
              '"tensor rank decomposition" AND "condition number"',
              '"infinite average condition number" AND "tensor"',
              '"Vannieuwenhoven" AND "infinite" AND "rank decomposition"'):
        run('https://api.openalex.org/works',
            {'search': q, 'sort': 'publication_date:desc', 'per_page': 100, 'select': 'id,doi,title'}, openalex)
        sleep(5)
    for q in ('"condition number" AND "tensor rank"', '"tensor decomposition" AND "condition number"',
              '"matrix pencil" AND "condition number"', '"Gaussian identifiable tensors"'):
        run('https://zenodo.org/api/records', {'q': q, 'sort': 'mostrecent', 'size': 25}, zenodo)
        sleep(1)
    for q in ('TR05', 'TR-05', 'tensor rank decomposition', 'Gaussian identifiable tensor',
              'Vannieuwenhoven', 'tensor condition number'):
        run('https://hexagonmath.org/search', {'q': q, 'per_page': 100}, hexagon)
        sleep(0.7)
