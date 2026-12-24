"""Triangular certificates. For a weight piece: steps (a_i, Y_i), Y_i = combination of monomials with leading monomial y_i, such that
 d Y_i contains a_i, and no a_j with j < i; the other monomials of Y_i are y_j with j < i; every monomial outside degree kappa is some a_i or y_i."""
from math import gcd, lcm
from monomials import *
def tri(L, B):
    by = defaultdict(list)
    for m in B: by[deg(L, m)].append(m)
    ks = sorted(by); A = set(); steps = []; crit = {}
    for k in reversed(range(min(ks) - 1, max(ks) + 1)):
        # columns: monomials of degree k + 1 that are not rows of the step before
        cols = {b: [dict(d(L, b)), {b: 1}] for b in by.get(k + 1, []) if b not in A}; row = defaultdict(set)
        for b, (c, _) in cols.items():
            for x in c: row[x].add(b)
        while True:
            dead = [b for b in cols if not cols[b][0]]
            for b in dead: crit.setdefault(k + 1, []).append(b); del cols[b]
            if not cols: break
            best = None
            for x, s in row.items():
                if s:
                    for b in s:
                        t = ((len(s) - 1) * len(cols[b][1]) , (len(s) - 1) * (len(cols[b][0]) - 1), abs(cols[b][0][x]) != 1, len(cols[b][1]), x, b)
                        if best is None or t < best[0]: best = (t, x, b)
            _, x, b = best; c, y = cols.pop(b)
            for t in c: row[t].discard(b)
            steps.append((x, b, y)); A.add(x)
            for q in list(row[x]):
                c2, y2 = cols[q]; f, g = c2[x], c[x]; l = lcm(f, g); p1, p2 = l // g, l // f
                for t in c2: row[t].discard(q)
                c2 = {t: p2 * u for t, u in c2.items()}; y2 = {t: p2 * u for t, u in y2.items()}; addto(c2, c, -p1); addto(y2, y, -p1)
                g0 = 0
                for u in list(c2.values()) + list(y2.values()): g0 = gcd(g0, u)
                if g0 > 1: c2 = {t: u // g0 for t, u in c2.items()}; y2 = {t: u // g0 for t, u in y2.items()}
                cols[q] = [c2, y2]
                for t in c2: row[t].add(q)
            row[x] = set()
    if len(crit) > 1: return None
    return (next(iter(crit)) if crit else 99), steps
def check_tri(L, B, kap, steps):
    a, y = set(), set()
    for x, b, Y in steps:
        R = {}
        for t, u in Y.items(): addto(R, d(L, t), u)
        if Y.get(b, 0) == 0 or any(t != b and t not in y for t in Y) or R.get(x, 0) == 0 or any(t in a for t in R): return False
        a.add(x); y.add(b)
    return all(deg(L, b) == kap or b in a or b in y for b in B)
