"""Cross-check all 33 Lean trace seed hypotheses against the Python inventory.

Run from the project root after 'lake build TR31.MixedTrace'.
The Lean evaluation only exports data for comparison. No result from this
program is used as a premise or proof in Lean. It checks the metadata only.
The separate replay program checks determinants.
"""
from ast import literal_eval
from itertools import islice
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from mixed import fixed


def lean_inventory():
    with TemporaryDirectory() as folder:
        src = Path(folder, "TraceList.lean")
        src.write_text("import TR31.MixedTrace\nopen TR31.Mixed\n"
                       "#eval traceSeeds.map TraceSeed.summary\n")
        out = run(["lake", "env", "lean", str(src)], check=True,
                  capture_output=True, text=True).stdout
    return sorted((n, h, tuple(groups), order)
                  for n, h, groups, order in literal_eval(out))


def main():
    actual = lean_inventory()
    expected = sorted((n, h, groups, order)
                      for _, n, h, groups, order in islice(fixed(), 33))
    if len(actual) != 33 or len({(n, h) for n, h, _, _ in actual}) != 33:
        raise ValueError("Unexpected trace inventory size or repeated cut count and dimension")
    if actual != expected:
        raise ValueError(("Inventory mismatch", set(actual) ^ set(expected)))
    print("All 33 Lean seed hypotheses match code/mixed.py.")
    print("Each triple gives counts of full, partial and carrier frames.")
    print("The first triple has tag 0 and further triples have successive positive tags.")
    print("This comparison checks metadata only.")
    print()
    print(" n  h  order  counts")
    for n, h, groups, order in sorted(actual, key=lambda row: (row[1], row[0])):
        text = " ".join(str(groups[i:i+3]) for i in range(0, len(groups), 3))
        print(f"{n:2}  {h}  {order:5}  {text}")


if __name__ == "__main__":
    main()
