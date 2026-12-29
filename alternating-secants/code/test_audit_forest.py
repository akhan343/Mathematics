"""Adversarial and positive tests for the standalone forest replay."""
from collections import Counter
from unittest import TestCase, main

from audit_forest import (HighReader, State, dual, endpoints, initial, layered_job,
                          numeric_key, promoted, rank_minor, read_witness, visit)


class ForestTests(TestCase):
    def test_endpoint_counts(self):
        expected = {'compact': 20, 'compact-extra': 11, 'middle4': 413, 'middle5': 119}
        for name, size in expected.items():
            self.assertEqual(len(set(endpoints(name))), size)

    def test_two_initial_runs(self):
        left, right = initial(4, 26, 168, -2, 24, 10)
        self.assertEqual(left.weight()+right.weight(), 14950)
        self.assertEqual(left.other[0][0], left.other[1][0])
        self.assertEqual([k for _, k in left.other], [10, 18, 1])
        self.assertEqual(left, dual(dual(left)))
        for part in (-1, 0, 28, 29, True):
            with self.assertRaises(AssertionError):
                initial(4, 26, 168, -2, 24, part)
        with self.assertRaises(AssertionError):
            initial(4, 26, 168, -3, 24)

    def test_promotion(self):
        state = State(3, 10, (5, 0, 0, 0), ())
        with self.assertRaises(AssertionError):
            state.prefix()
        promoted(state, 21, 4, 11)
        for k, p, N in [(22, 4, 11), (-1, 4, 11), (21, 2, 11), (21, 4, 10)]:
            with self.assertRaises(AssertionError):
                promoted(state, k, p, N)
        with self.assertRaises(AssertionError):
            promoted(State(3, 9, (1, 0, 0, 0), ()), 1, 4, 11)
        with self.assertRaises(AssertionError):
            promoted(State(3, 10, (0, 0, 0, 0), (((7, 56), 1),)), 1, 4, 11)

    def test_no_missing_leaves(self):
        state = State(3, 11, (0, 1, 0, 2), ())
        for tree in ['direct', 'fail', ['dual'], ['pro', 1, 2]]:
            with self.assertRaises(AssertionError):
                visit(state, tree, 4, 12, set(), Counter())
        used = set()
        visit(state, ['dual', 'num'], 4, 12, used, Counter())
        self.assertEqual(used, {numeric_key(state)})

    def test_leaf_binding(self):
        state = State(3, 10, (1, 0, 0, 0), ())
        labels = {}
        tag = '(.num 3 10 TR31.Binary.Patch0000.groups TR31.Binary.Patch0000.valid)'
        HighReader(tag, Counter(), labels).tree(state)
        self.assertEqual(labels['Patch0000'], numeric_key(state))
        with self.assertRaises(AssertionError):
            HighReader(tag, Counter(), labels).tree(State(3, 10, (0, 1, 0, 0), ()))
        with self.assertRaises(AssertionError):
            bad = tag.replace('0000.valid', '0001.valid')
            HighReader(bad, Counter(), labels).tree(state)

    def test_minor(self):
        # Degree one, two columns, identity and an absent second coordinate.
        source = ('binaryGroups% 2 [0x9]\nbinaryMaps% [0x2000001]\n'
                  'public theorem valid : Independent 1 2 groups :=\n')
        key, maps = read_witness(source)
        self.assertEqual(rank_minor(*key, maps), [1, 2])
        with self.assertRaises(ValueError):
            rank_minor(*key, [1])

    def test_bad_split_count(self):
        left = (1220476, 68816, 4497, 0, 42727, 505, 85, 426, 11)
        right = (0, 89951, 378111, 481071, 215055, 5, 53721, 426, 890)
        layered_job(6, 92, 1379243, (1289292, 89951, 0, left, right))
        with self.assertRaises(AssertionError):
            layered_job(6, 92, 1379243, (1289292, 89951, 0, (0, *left[1:]), right))


if __name__ == '__main__':
    main()
