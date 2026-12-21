"""Negative controls for the independent verifier, using in-memory copies."""

import copy
import json
import resource
import sys
import time
import unittest

from check_triples import SOURCE, check_group


class TripleTests(unittest.TestCase):
    def test_detects_corruption(self):
        sparse = json.loads(SOURCE.read_bytes())
        ordinary, twisted = json.loads(
            SOURCE.with_name("dense_triples.json").read_bytes()
        )["pairs"]
        for data, twist in [(sparse, None), (ordinary, False), (twisted, True)]:
            check_group(data, twist)
            for i in range(len(data["solutions"])):
                for what in ("point", "inverse", "duplicate"):
                    with self.subTest(twist=twist, seed=i, change=what):
                        altered = copy.deepcopy(data)
                        points = altered["solutions"]
                        if what == "duplicate":
                            points[i] = points[(i + 1) % len(points)]
                        else:
                            row = points[i][what]
                            row[-1] = (row[-1] + 1) % 17
                        with self.assertRaises(AssertionError):
                            check_group(altered, twist)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    start = time.monotonic()
    run = unittest.main(verbosity=2, exit=False)
    print(
        "Python",
        sys.version.split()[0],
        "seconds",
        time.monotonic() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )
    sys.exit(0 if run.result.wasSuccessful() else 1)
