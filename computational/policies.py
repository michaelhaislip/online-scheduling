"""Worst-case ratio of simple fixed online rules on the same instances (adversary
search as in game.py, but the algorithm's move is fixed by the rule)."""
from fractions import Fraction
from functools import lru_cache
import sys
from game import splits, opt_step, opt_finish, solve, schwarz_lb


def rule_move(rule, u, w, cap, t):
    opts = list(splits(u, w, cap))
    if rule == 'SRPT':   # finish 1-left jobs first
        return max(opts, key=lambda s: s[0])
    if rule == 'LRPT':   # start 2-jobs first
        return max(opts, key=lambda s: s[1])
    if rule == 'HALF':   # hedge: split capacity evenly between finishing and starting
        n = min(cap, u + w)
        x = min(u, max(n - w, (n + 1) // 2))
        return x, n - x
    raise ValueError(rule)


def worst(rule, k1, k2, m):
    @lru_cache(maxsize=None)
    def V(t, u, w, alg, front):
        if u == 0 and w == 0:
            return Fraction(alg, opt_finish(front, t, m))
        best = None
        for cap in range(1, m + 1):
            nf = tuple(sorted(opt_step(front, t, cap).items()))
            x, y = rule_move(rule, u, w, cap, t)
            v = V(t + 1, u - x + y, w - y, alg + t * x, nf)
            best = v if best is None or v > best else best
        return best
    return V(1, k1, k2, 0, (((k1, k2), 0),))


if __name__ == '__main__':
    for k in range(1, int(sys.argv[1]) + 1):
        print(k, {r: str(worst(r, k, k, 2 * k)) for r in ('SRPT', 'LRPT', 'HALF')}, flush=True)
