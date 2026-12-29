#!/usr/bin/env python3
"""Generate finite dimension-transfer plans for Theorem thm:pencil-transfer.

Usage: python3 make_plan.py P Q n | python3 check_plan.py
Output is a JSON object.  Slots 0 and 1 are the distinguished slots.
The verifier does not import this generator.
"""
from __future__ import annotations

import argparse
import json
import sys


def even_parts(total: int, slots: int) -> list[int]:
    base, extra = divmod(total, slots)
    return [base + (j < extra) for j in range(slots)]


def route(P: int, supply: list[int], demand: list[int]) -> list[list[int]]:
    """Return [sender, receiver, number of units] by circular interval matching."""
    if sum(supply) != sum(demand) or sum(supply) <= 3 * P:
        raise ValueError("invalid transport totals")
    positive = [i for i, (u, v) in enumerate(zip(supply, demand)) if u > v]
    negative = [i for i, (u, v) in enumerate(zip(supply, demand)) if u < v]
    order = [i for i, (u, v) in enumerate(zip(supply, demand)) if u == v]
    partial = 0
    while positive or negative:
        i = (negative if partial > 0 else positive).pop()
        partial += supply[i] - demand[i]
        order.append(i)
    left = [[i, supply[i]] for i in order if supply[i]]
    right = [[i, demand[i]] for i in order if demand[i]]
    # Shift the demand partition by 3P and cut the circle at 3P.
    k = 0
    offset = 3 * P
    while offset >= left[k][1]:
        offset -= left[k][1]
        k += 1
    left = left[k:] + left[:k]
    if offset:
        left.append([left[0][0], offset])
        left[0][1] -= offset
    matches = []
    a = b = 0
    while a < len(left):
        src, x = left[a]
        dst, y = right[b]
        count = min(x, y)
        matches.append([src, dst, count])
        left[a][1] -= count
        right[b][1] -= count
        a += x == count
        b += y == count
    return matches


def make_plan(P: int, Q: int, n: int) -> dict:
    M, b = 2 * P * Q, P + Q - 1
    r, slack = divmod(n * M, n + b)
    h = r // n
    if not (10_000 <= P <= Q <= 2 * P and n >= 500 and 5 * h >= 2 * P and h <= P - 250):
        raise ValueError("format outside theorem hypotheses")
    m = n // 2
    counts = [h] * m + even_parts(r - m * h, n - m)
    pairs = [0, 0] + [1] * (m - 2) + [20] * (n - m)
    spare = [0] * m + even_parts(slack, n - m)
    capacities = [M - r - (b - d) * l - s for d, l, s in zip(pairs, counts, spare)]
    ones = [c % 20 for c in capacities]
    budget = (m - 2) * h
    mean = (budget - ones[0] - ones[1]) // (n - 2)
    for i in range(2, n):
        ones[i] += 20 * ((mean - ones[i]) // 20)
    difference = budget - sum(ones)
    if difference % 20 or not (0 <= difference <= 20 * (n - 2)):
        raise ArithmeticError("inconsistent residues")
    for i in range(difference // 20):
        ones[2 + i] += 20
    twenties = [(C - J) // 20 for C, J in zip(capacities, ones)]
    deliveries = []
    for weight, needs in [(1, ones), (20, twenties)]:
        supply = [l if d == weight else 0 for d, l in zip(pairs, counts)]
        deliveries.extend(route(P, supply, needs))
    return {"format": [P, Q, n], "counts": counts, "pairs": pairs,
            "deliveries": deliveries}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("P", "Q", "n"):
        parser.add_argument(key, type=int)
    args = parser.parse_args()
    json.dump(make_plan(args.P, args.Q, args.n), sys.stdout, separators=(",", ":"))
    print()
