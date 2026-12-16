"""Exact small-grid checks for the inequalities in the manuscript.

One tick is 1/q of a time unit. Job sizes, work, and times below are in ticks.
All capacity choices include idling. No third-party packages or solver imports.
"""
from itertools import combinations, combinations_with_replacement, product
import unittest


def profile(r, q):
    return tuple(sum(max(0, x - h*q) for x in r) for h in range(5))


def advance(states, c, ticks):
    """Labeled residual vectors reachable by actual tick assignments."""
    for _ in range(ticks):
        after = set()
        for r in states:
            active = [i for i, x in enumerate(r) if x]
            for count in range(min(c, len(active)) + 1):
                for run in combinations(active, count):
                    z = list(r)
                    for i in run:
                        z[i] -= 1
                    after.add(tuple(z))
        states = after
    return states


def serial(r):
    """Sum of completion delays in ticks under shortest processing time first."""
    return sum(i*x for i, x in enumerate(sorted(r, reverse=True), 1))


class WithinSlot(unittest.TestCase):
    def test_fractional_step(self):
        # Include arbitrary starting residuals, even if not reachable together.
        for q in (2, 3):
            for r in combinations_with_replacement(range(3*q + 1), 3):
                before = profile(r, q)
                for c in range(1, 4):
                    floor = tuple(max(x - c*q, y) for x, y in zip(before, before[1:]))
                    choices = [range(min(x, q)+1) for x in r]
                    for service in product(*choices):
                        if sum(service) > c*q:
                            continue
                        after = profile([x-y for x, y in zip(r, service)], q)
                        self.assertTrue(all(x >= y for x, y in zip(after, floor)))
                    if all(x % q == 0 for x in r):
                        lrpt = [max(0, x-q) if i >= len(r)-c else x for i, x in enumerate(r)]
                        self.assertEqual(profile(lrpt, q)[:-1], floor)

    def test_boundary_charge(self):
        # Each tuple lists the ticks in which a single job is actually served.
        for q, p in product((2, 3, 4), (1, 2, 3)):
            for served in combinations(range(5*q), p*q):
                completion = served[-1]+1
                charge = sum(t//q + 1 for t in served)
                self.assertLessEqual(charge, p*completion)

    def test_two_continuations(self):
        for d, k, q in [(2, 2, 3), (3, 1, 4), (3, 2, 2), (4, 1, 3)]:
            jobs = (d*q,)*k + (q,)*((d-1)*k)
            for r in advance({jobs}, k, (d-1)*q):
                short = (d-1)*k*q - sum(r[k:])
                # Full parallel service minimizes every residual on A.
                a = tuple(max(0, x-q) for x in r)
                self.assertGreaterEqual(sum(a), short)
                self.assertGreaterEqual(2*d*q*serial(a), short**2)
                self.assertGreaterEqual(2*q*serial(r), (d*k*q-short)**2)

    def test_counterexample_and_partial_shorts(self):
        # D=3, k=1. Each tuple names the jobs run in a full slot of A.
        r = [3, 1, 1]
        cost = 0
        for c, run in zip((1, 1, 3, 1), [(1,), (0,), (0, 2), (0,)], strict=True):
            self.assertLessEqual(len(run), c)
            cost += sum(x > 0 for x in r)
            for j in run:
                r[j] -= 1
        self.assertEqual(r, [0, 0, 0])
        self.assertEqual(cost, 8)
        # D=2, k=2, q=4. Neither short finishes, yet serial delays sum to
        # 7 time units, strictly below the old count-based bound 4^2/2.
        r = (7, 7, 1, 1)
        self.assertIn(r, advance({(8, 8, 4, 4)}, 2, 4))
        self.assertEqual(serial(r), 7*4)
        self.assertLess(serial(r), 4*4**2//2)
