"""Cheaper certificates for the expensive weights: random tie-breaking. python improve.py <seconds>"""
from gen_basis import *
import random
from math import gcd
def cost(L, st):
    A = set(); c = 0
    for x, y, Y in st:
        t = [m for z in Y for m in d(L, z)]; c += 30 * len(Y) + 13 * len(t) + sum(m in A for m in t) * len(t); A.add(x)
    return c
def tri_rnd(L, B, rng):
    by = defaultdict(list)
    for m in B: by[deg(L, m)].append(m)
    ks = sorted(by); A = set(); steps = []; crit = {}; pri = {m: rng.random() for m in B}; al = rng.choice([1, 2, 4])
    for k in reversed(range(min(ks) - 1, max(ks) + 1)):
        cols = {b: [dict(d(L, b)), {b: 1}] for b in by.get(k + 1, []) if b not in A}; row = defaultdict(set)
        for b, (c, _) in cols.items():
            for x in c: row[x].add(b)
        while True:
            for b in [b for b in cols if not cols[b][0]]: crit.setdefault(k + 1, []).append(b); del cols[b]
            if not cols: break
            best = None
            for x, s in row.items():
                if s:
                    n = len(s) - 1
                    for b in s:
                        t = (n * len(cols[b][1]) ** al, n * (len(cols[b][0]) - 1), abs(cols[b][0][x]) != 1, len(cols[b][1]), pri[x] + pri[b])
                        if best is None or t < best[0]: best = (t, x, b)
            _, x, b = best; c, y = cols.pop(b)
            for t in c: row[t].discard(b)
            steps.append((x, b, y)); A.add(x)
            for q in list(row[x]):
                c2, y2 = cols[q]; f, g = c2[x], c[x]; l = lcm(f, g); p1, p2 = l // g, l // f
                for t in c2: row[t].discard(q)
                c2 = {t: p2 * u for t, u in c2.items()}; y2 = {t: p2 * u for t, u in y2.items()}; addto(c2, c, -p1); addto(y2, y, -p1); g0 = 0
                for u in list(c2.values()) + list(y2.values()): g0 = gcd(g0, u)
                if g0 > 1: c2 = {t: u // g0 for t, u in c2.items()}; y2 = {t: u // g0 for t, u in y2.items()}
                cols[q] = [c2, y2]
                for t in c2: row[t].add(q)
            row[x] = set()
    return (next(iter(crit)) if crit else 99), steps
def decode(st):
    out = []
    for e in st:
        z = lambda u: -(u // 2) - 1 if u & 1 else u // 2
        a, u, y, c = [e >> 16 * i & 65535 for i in range(4)]; Y = {y: z(u)}
        for i in range(c): Y[e >> (80 + 32 * i) & 65535] = z(e >> (64 + 32 * i) & 65535)
        out.append((a, y, Y))
    return out
def job(a):
    E, x, B, st, sec = a; L = E['L']; rng = random.Random(x); best = cost(L, st); c0 = best; k0 = None; t0 = time.time()
    while time.time() - t0 < sec:
        k, s = tri_rnd(L, B, rng); c = cost(L, s)
        if c < best: assert check_tri(L, B, k, s); best, k0, st = c, k, s
    return E['i'], x, c0, best, k0, [digs([a, toN(Y[y]), y, len(Y) - 1] + [t for m, u in Y.items() if m != y for t in (toN(u), m)]) for a, y, Y in st]
if __name__ == '__main__':
    Es, C = pickle.load(open('basis_data.pkl', 'rb')); T = float(sys.argv[1]); J = []
    for E in Es:
        P = monos(E['L'], E['c'])
        for x, k, st, n in C[E['i']]:
            if n: s = decode(st); J.append((cost(E['L'], s), E, x, P[x], s, n))
    J.sort(key=lambda j: -(j[0] - 230 * j[5])); tot = sum(j[0] for j in J); n = 400; print('total cost', tot, 'of the', n, 'worst', sum(j[0] for j in J[:n]))
    with mp.Pool(3) as pool: R = pool.map(job, [(j[1], j[2], j[3], j[4], 3 * T / n) for j in J[:n]], chunksize=4)
    D = {(i, x): (k, st) for i, x, c0, c1, k, st in R if k is not None}; print('now', sum(r[3] for r in R))
    for i in C: C[i] = [(x, *(D[i, x] if (i, x) in D else (k, st)), n) for x, k, st, n in C[i]]
    pickle.dump((Es, C), open('basis_data.pkl', 'wb'))
