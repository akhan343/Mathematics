"""Negative controls for the two external certificate readers. Run in symplectic-ed."""
from copy import deepcopy
import json
from pathlib import Path
import platform
import resource
import sys
import time
from unittest.mock import patch

import flint
import check_nine as nine
import check_tape as tape


def rejects(label, expected, action):
    try:
        action()
    except ArithmeticError as exc:
        if str(exc) != expected:
            raise
        print(label, "rejected by", exc)
        return
    raise RuntimeError("invalid data accepted for " + label)


def run():
    cert = json.loads(Path("certificates/nine.json").read_text())
    free, _, _ = nine.reduce_linear()
    broken = deepcopy(cert)
    broken["polynomial"] = [0]*32+[1]
    rejects("multiplicity", "squarefree degree", lambda: nine.verify(broken, free))
    broken = deepcopy(cert)
    broken["matrix"][0][0] += 1
    rejects("diagonal perturbation", "support", lambda: nine.verify(broken, free))
    broken = deepcopy(cert)
    broken["matrix"][1][1] += 1
    rejects("off-diagonal perturbation", "orbit", lambda: nine.verify(broken, free))
    broken = deepcopy(cert)
    broken["matrix"] = [[v[0]]+[0]*31 for v in broken["matrix"]]
    rejects("constant list", "separation or nonzero directions", lambda: nine.verify(broken, free))

    words = tape.load()
    # The residual numerator occupies 224 bits starting at bit 122.
    corrupt = words[0] | (((1<<224)-1)<<122)
    rejects("inflated residual", "bad scalar certificate", lambda: tape.unpack(corrupt))
    with patch.object(tape, "load", return_value=[words[0],words[0]]):
        rejects("duplicate interval", "overlap or bad denominator", lambda: tape.check([]))


if __name__ == "__main__":
    start = time.monotonic()
    print(platform.platform(), sys.version.split()[0], "python-flint",flint.__version__,
          "deterministic exact tests on in-memory copies")
    run()
    print("seconds",time.monotonic()-start,"maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
