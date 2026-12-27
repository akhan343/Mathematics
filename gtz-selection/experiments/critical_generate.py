#!/usr/bin/env python3
"""Emit proof terms for all local branches in RA18.SharpCases.

The generated Lean proof makes case splits directly on five real vectors. No
truth table or search result is trusted by the theorem. The independent audit
critical_coherence.py enumerates all normalized graphs instead.
"""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path

OUT = Path(__file__).resolve().parent.parent / "lean" / "RA18" / "SharpCases.lean"
ORDER = "MmPp"  # negative large, negative small, positive large, positive small
FORBIDDEN = {
    "single": "pMMMMM",
    "path": "pMMpMp",
    "clique": "MMMMMM",
    "cycle": "MppMppMMMM",
    "two": "MpMMpMMMMm",
    "oneLarge": "MmMMmMMMPm",
}
BASE = {(0, 1): "M", (0, 2): "M", (1, 2): "p"}
HYP = """(h : Bad u)
    (e01 : Mark M (gram u 0 1)) (e02 : Mark M (gram u 0 2)) (e12 : Mark p (gram u 1 2))"""


def extension(v, triple):
    return {(i, v): triple[i] for i in range(3)}


def facts(v, triple):
    return " ∧ ".join(f"Mark {z} (gram u {i} {v})" for i, z in enumerate(triple))


def cname(i, j):
    return f"e{i}{j}" if i < j else f"e{j}{i}.sym"


def bools(bits):
    return "![" + ",".join(str(x).lower() for x in bits) + "]"


def refute(graph, n):
    for i, j, k in combinations(range(n), 3):
        edges = [(i, j), (i, k), (j, k)]
        tags = [graph[e] for e in edges]
        m = sum(t.isupper() for t in tags)
        positive = sum(t.lower() == "m" for t in tags) % 2 == 0
        if m != 0 and (not positive or m == 2):
            continue
        if m == 1:
            j, k = edges[next(x for x, t in enumerate(tags) if t.isupper())]
            i, = set(sum(edges, ())) - {j, k}
        name = {0: "all_small", 1: "mixed", 3: "all_large"}[m]
        tail = "rfl rfl rfl" + (" rfl" if m else "")
        return (f"{name} (h.fail {i} {j} {k} (by decide) (by decide) (by decide)) "
                f"{cname(i,j)} {cname(i,k)} {cname(j,k)} {tail}")
    for name, pattern in FORBIDDEN.items():
        size = 4 if len(pattern) == 6 else 5
        for p in permutations(range(n), size):
            for rest in product([False, True], repeat=size-1):
                flip = (False,)+rest
                terms = []
                for a, (i, j) in zip(pattern, combinations(range(size), 2)):
                    v, w = p[i], p[j]
                    color = graph[tuple(sorted((v, w)))]
                    if flip[i] != flip[j]:
                        color = color.translate(str.maketrans("mMpP", "pPmM"))
                    if color != a:
                        break
                    t = cname(v, w)
                    if flip[i] or flip[j]:
                        t = f"({t}.flip {str(flip[i]).lower()} {str(flip[j]).lower()})"
                    terms.append(t)
                else:
                    order = p+tuple(sorted(set(range(5))-set(p)))
                    switched = flip+(False,)*(5-size)
                    perm = "!["+",".join(map(str, order))+"]"
                    shifted = f"(h.shift (p := {perm}) (by decide) {bools(switched)})"
                    return f"{name} {shifted} " + " ".join(terms)
    return None


def generate():
    lines = ["""module
public import RA18.SharpGraph
@[expose] public section
/-! Finite sign analysis with a fixed positive triangle.
Regenerate with experiments/critical_generate.py. -/
noncomputable section
namespace RA18.Coherence.Sharp
open Tag
variable {u : U}
"""]
    cases = list(product("Mm", ORDER, ORDER))
    proofs = {v: refute(BASE | extension(3, v), 4) for v in cases}
    good = [v for v in cases if proofs[v] is None]
    if len(good) != 6:
        raise AssertionError(good)
    lines += ["private def Possibilities (u : U) (j : Fin 5) : Prop :=",
              "  " + " ∨\n  ".join(f"({facts('j', x)})" for x in good),
              "", f"set_option maxHeartbeats 1000000 in\nprivate lemma nextSlot {HYP}",
              "    (h03 : gram u 0 3 ≤ 0) : Possibilities u 3 := by",
              "  unfold Possibilities",
              "  rcases split_minus (h.bound 0 3 (by decide)) h03 with e03|e03 <;>",
              "    rcases split_edge (h.bound 1 3 (by decide)) with e13|e13|e13|e13 <;>",
              "    rcases split_edge (h.bound 2 3 (by decide)) with e23|e23|e23|e23"]
    for x in cases:
        term = proofs[x]
        if term:
            lines.append("  · exact False.elim ("+term+")")
            continue
        idx = good.index(x)
        term = "⟨e03,e13,e23⟩"
        if idx < len(good)-1:
            term = "Or.inl "+term
        for _ in range(idx):
            term = f"Or.inr ({term})"
        lines.append("  · exact "+term)
    for i, x in enumerate(good):
        lines += ["", "set_option maxHeartbeats 1000000 in",
                  f"private lemma slot{i} {HYP}",
                  f"    (hx : {facts(3,x)}) (hy : Possibilities u 4) : False := by",
                  "  obtain ⟨e03,e13,e23⟩ := hx",
                  "  unfold Possibilities at hy",
                  "  rcases hy with "+"|".join(["⟨e04,e14,e24⟩"]*6)+" <;>",
                  "    rcases split_edge (h.bound 3 4 (by decide)) with e34|e34|e34|e34"]
        for y, z in product(good, ORDER):
            proof = refute(BASE | extension(3,x) | extension(4,y) | {(3,4):z}, 5)
            if proof is None:
                raise AssertionError((x,y,z))
            lines.append("  · exact "+proof)
    lines += ["",f"lemma impossible {HYP}",
              """    (h03 : gram u 0 3 ≤ 0) (h04 : gram u 0 4 ≤ 0) : False := by
  have hx := nextSlot h e01 e02 e12 h03
  have hy : Possibilities u 4 := nextSlot
    (h.shift (p := ![0,1,2,4,3]) (by decide) ![false,false,false,false,false]) e01 e02 e12 h04
  unfold Possibilities at hx
  rcases hx with hx|hx|hx|hx|hx|hx"""]
    lines.extend(f"  · exact slot{i} h e01 e02 e12 hx hy" for i in range(len(good)))
    return "\n".join(lines) + "\n\nend RA18.Coherence.Sharp\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    code = generate()
    if args.check:
        if OUT.read_text() != code:
            raise SystemExit("Generated Lean source differs")
        print("Regenerated all six extension types and 144 completions")
    else:
        OUT.write_text(code)
