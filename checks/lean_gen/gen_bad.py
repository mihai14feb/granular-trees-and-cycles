"""Certificates that the forbidden graphs are not granular: one weight, two degrees, for each a cycle and a functional that vanishes on boundaries."""
import sys, pickle, time, random, itertools, multiprocessing as mp
from gen_basis import *
from collections import Counter
P0 = 2147483629
def sizes(L):
    C = Counter({0: 1})
    for l in L[::-1]:
        w = sum(1 << 4 * v for v in l[1:]); D = Counter(C)
        for x, c in C.items(): D[x + w] += c
        C = D
    return C
def basis_at(L, x):
    """monomials of weight x"""
    out = []; n = max(v for l in L for v in l[1:]) + 1; cn = [[0] * n for _ in range(len(L) + 1)]
    for i in range(len(L) - 1, -1, -1):
        cn[i] = cn[i + 1][:]
        for v in L[i][1:]: cn[i][v] += 1
    def go(i, w, m):
        if any(w[v] < 0 or w[v] > cn[i][v] for v in range(n)): return
        if i == len(L): out.append(m); return
        go(i + 1, w, m); w = w[:]
        for v in L[i][1:]: w[v] -= 1
        go(i + 1, w, m | 1 << i)
    go(0, [x >> 4 * v & 15 for v in range(n)], 0); return out
def rref(rows, p=P0):
    """sparse elimination mod p; rows: list of dicts; returns pivots {col: row}"""
    piv = {}
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c in piv:
                f = r[c]
                for k, v in piv[c].items():
                    t = (r.get(k, 0) - f * v) % p
                    if t: r[k] = t
                    else: r.pop(k, None)
            else:
                i = pow(r[c], -1, p); piv[c] = {k: v * i % p for k, v in r.items()}; break
    return piv
def ranks(L, B):
    by = defaultdict(list)
    for m in B: by[deg(L, m)].append(m)
    rk = {k: len(rref([d(L, m) for m in by[k]])) for k in by}
    return {k: len(by[k]) - rk[k] - rk.get(k + 1, 0) for k in by}
def find(args):
    i, n, m = args; H = nx.Graph(); H.add_edges_from((a, b) for a in range(n) for b in range(a) if m >> 16 * a + b & 1)
    L = [('E', b, a) for a in range(n) for b in range(a) if m >> 16 * a + b & 1] + [('V', v) for v in range(n)]
    dg = [H.degree(v) for v in range(n)]; C = sizes(L); t0 = time.time()
    X = sorted((c, x) for x, c in C.items() if all(1 <= (x >> 4 * v & 15) <= dg[v] for v in range(n)))
    for c, x in X:
        h = {k: v for k, v in ranks(L, basis_at(L, x)).items() if v}
        if len(h) > 1: return i, n, m, x, c, h, time.time() - t0
    return i, n, m, None, None, None, time.time() - t0
if __name__ == '__main__':
    forb, base, trees, cyc, N0 = pickle.load(open('search_data.pkl', 'rb')); t0 = time.time()
    T = [(i, len(H), code(H)) for i, H in enumerate(forb)]; R = {}
    with mp.Pool(1) as pool:
        it = pool.imap_unordered(find, T, chunksize=1)
        while time.time() - t0 < 80:
            try: r = it.next(timeout=80 - (time.time() - t0)); R[r[0]] = r
            except (StopIteration, mp.TimeoutError): break
        pool.terminate()
    pickle.dump(R, open('bad_weights.pkl', 'wb')); print(len(R), 'of', len(T), Counter(r[1] for r in R.values()))
    for r in R.values(): print(r[0], r[1], hex(r[3]) if r[3] else r[3], r[4], r[5], f'{r[6]:.1f}s')
