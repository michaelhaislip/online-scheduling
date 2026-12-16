"""Exact optimal competitive ratio for small instances of
P, fail | pmtn, p_j in {1,2} | sum C_j  (Schwarz 2010, Thm 2.2.1).

Model (as in Schwarz's construction, Sec. 2.2.1): m identical machines, unit time
steps; at the start of step t the adversary reveals how many machines m_t in
{1..m} are available; preemption and migration allowed, a job runs on at most
one machine per step.  The job set (k1 unit jobs, k2 jobs of length 2) is known.
A job with one unit left is equivalent to a unit job, so a schedule's state is
(u, w) = (#jobs with 1 unit left, #jobs with 2 units left).

We compute  V = min over online algorithms  max over availability sequences  ALG/OPT
exactly by minimax search.  OPT is tracked as a Pareto set of reachable offline
states, so histories that are equivalent for OPT are merged.

Non-idling is assumed for both ALG and OPT (doing more work never hurts with
preemption); the algorithm's only decision is how many unit-remaining vs.
fresh 2-jobs to run.
"""
from fractions import Fraction
from functools import lru_cache
import sys


def splits(u, w, cap):
    n = min(cap, u + w)
    for x in range(max(0, n - w), min(u, n) + 1):
        yield x, n - x  # x jobs with 1 left (complete now), y fresh 2-jobs (become 1-left)


def opt_step(front, t, cap):
    new = {}
    for (u, w), c in front:
        for x, y in splits(u, w, cap):
            s = (u - x + y, w - y)
            v = c + t * x
            if v < new.get(s, 1 << 60):
                new[s] = v
    return new


def opt_finish(front, t, m):
    """Cheapest completion of OPT when all m machines are available from step t on."""
    best = None
    for (u, w), c in front:
        cur = {(u, w): c}
        tt = t
        while (0, 0) not in cur or len(cur) > 1:
            cur = opt_step(cur.items(), tt, m)
            tt += 1
            if (0, 0) in cur and all(k == (0, 0) for k in cur):
                break
        v = cur[(0, 0)]
        best = v if best is None else min(best, v)
    return best


def solve(k1, k2, m):
    @lru_cache(maxsize=None)
    def V(t, u, w, alg, front):
        """Value (max ratio the adversary can force) before step t is revealed."""
        if u == 0 and w == 0:
            return Fraction(alg, opt_finish(front, t, m))
        best = None
        for cap in range(1, m + 1):
            nf = tuple(sorted(opt_step(front, t, cap).items()))
            # algorithm moves
            v = min(V(t + 1, u - x + y, w - y, alg + t * x, nf) for x, y in splits(u, w, cap))
            if best is None or v > best:
                best = v
        return best

    return V(1, k1, k2, 0, (((k1, k2), 0),))


def schwarz_lb(k):
    """Schwarz's bound for m = 2k, k unit + k two-unit jobs (Cor. 2.2.8 with the
    adversary's two patterns): min over j of max(A_k(j)/A_k(0), B_k(j)/B_k(k))."""
    A = lambda j: 4 * k + Fraction(j * (j - 1), 2)
    B = lambda j: 2 * k * k + 3 * k - 2 * k * j + j * j
    return min(max(A(j) / A(0), Fraction(B(j), B(k))) for j in range(0, k + 1))


if __name__ == '__main__':
    for k in range(1, int(sys.argv[1]) + 1):
        v = solve(k, k, 2 * k)
        lb = schwarz_lb(k)
        print(k, 2 * k, 'exact', v, float(v), 'schwarz_LB', lb, float(lb), flush=True)


def root_moves(k1, k2, m):
    """Optimal first moves: for each first-step availability cap, the splits
    (x unit-left jobs, y fresh 2-jobs) that attain the game value."""
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def V(t, u, w, alg, front):
        if u == 0 and w == 0:
            return Fraction(alg, opt_finish(front, t, m))
        return max(min(V(t + 1, u - x + y, w - y, alg + t * x, tuple(sorted(opt_step(front, t, cap).items())))
                       for x, y in splits(u, w, cap)) for cap in range(1, m + 1))

    front0 = (((k1, k2), 0),)
    out = {}
    for cap in range(1, m + 1):
        nf = tuple(sorted(opt_step(front0, 1, cap).items()))
        vals = {(x, y): V(2, k1 - x + y, k2 - y, x, nf) for x, y in splits(k1, k2, cap)}
        best = min(vals.values())
        out[cap] = ([s for s, v in vals.items() if v == best], str(best))
    return out
