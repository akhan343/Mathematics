"""Negative tests for the mirror fiber certificates, without running the generator."""
from copy import deepcopy
import json
import platform
import resource
import sys
import time

import flint
from mirror_route_check import FILE, check, nonsingular, poly


def reject(task, message):
    try:
        task()
    except ArithmeticError as e:
        if str(e) != message:
            raise
        print("rejected", message)
        return
    raise AssertionError("accepted damaged input for " + message)


def main():
    t = time.monotonic()
    print(sys.version.split()[0], platform.system(), "python-flint", flint.__version__,
          "exact arithmetic, no random choices")
    records = json.loads(FILE.read_text())["ranks"]
    a = deepcopy(records[3][0])
    a["polynomial"] = [0, 0, 1]
    reject(lambda: check(4, [a]), "square-free")
    a = deepcopy(records[3][0])
    a["projection"] = [0] * len(a["coordinates"])
    reject(lambda: check(4, [a]), "internal separation")
    reject(lambda: check(1, records[0] * 2), "packet separation")
    a = deepcopy(records[0][0])
    a["projection"].pop()
    reject(lambda: check(1, [a]), "projection size")
    a = deepcopy(records[0][0])
    # Alter the constant terms in the kernel of the separating form.
    u, v = a["projection"]
    a["coordinates"][0][0] += v
    a["coordinates"][1][0] -= u
    reject(lambda: check(1, [a]), "symplectic")
    reject(lambda: check(4, []), "packet count")
    # At one of the two roots the purported Jacobian vanishes. This exercises
    # the recursive zero-divisor branch of the modular pivot test.
    reject(lambda: nonsingular([[poly([0, 1])]], poly([0, -1, 1])),
           "Jacobian has a zero column")
    print("seconds", time.monotonic() - t, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()
