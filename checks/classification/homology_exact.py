"""Program A. Integral homology of the weight pieces, by edge sets and exact integer matrices (Smith normal form, python-flint).

For a weight mu the generators are the edge sets S with mu(v) - 1 <= deg_S(v) <= mu(v). The differential adds an edge uv whose ends
both satisfy deg_S = mu - 1. Usage: python homology_exact.py list | critical; it needs python-flint, and critical.pkl from complete.py"""
import itertools, pickle, sys, warnings, time; warnings.filterwarnings('ignore')
from multiprocessing import Pool
from math import prod
from flint import fmpz_mat
from graphs import the_list

def pieces(G):
    V = sorted(G); ix = {v: i for i, v in enumerate(V)}; E = sorted(tuple(sorted((ix[a], ix[b]))) for a, b in G.edges()); n = len(V)
    deg = [G.degree(v) for v in V]; P = {}
    for S in range(1 << len(E)):
        d = [0] * n
        for j, (a, b) in enumerate(E):
            if S >> j & 1: d[a] += 1; d[b] += 1
        for mu in itertools.product(*[[q for q in (d[i], d[i] + 1) if 1 <= q <= deg[i]] for i in range(n)]): P.setdefault(mu, []).append((S, tuple(d)))
    return V, E, P

def homology(E, mu, gens):
    """{number of edges: (free rank, torsion coefficients)}, only nonzero entries."""
    lev = {}
    for S, d in gens: lev.setdefault(bin(S).count('1'), []).append((S, d))
    rk = {}; tor = {}
    for k in lev:
        if k + 1 not in lev: continue
        pos = {S: i for i, (S, _) in enumerate(lev[k + 1])}; rows = []
        for S, d in lev[k]:
            X = [v for v in range(len(mu)) if d[v] == mu[v] - 1]; r = [0] * len(pos)
            for j, (a, b) in enumerate(E):
                if a in X and b in X and not S >> j & 1:
                    # contract with x_b, then with x_a, then multiply by y_j and move it to its place behind the remaining x's
                    s = X.index(b) + X.index(a) + (len(X) - 2) + bin(S & ((1 << j) - 1)).count('1')
                    r[pos[S | 1 << j]] = -1 if s % 2 else 1
            rows.append(r)
        D = fmpz_mat(rows).snf(); q = [abs(int(D[i, i])) for i in range(min(D.nrows(), D.ncols())) if D[i, i] != 0]
        rk[k] = len(q); tor[k + 1] = [x for x in q if x > 1]
    H = {k: (len(lev[k]) - rk.get(k, 0) - rk.get(k - 1, 0), tor.get(k, [])) for k in lev}
    return {k: v for k, v in H.items() if v[0] or v[1]}

def primes(x):
    P = set(); p = 2
    while x > 1:
        while x % p == 0: P.add(p); x //= p
        p += 1
    return P

def job(a):
    name, G = a; V, E, P = pieces(G); two = []; T = set(); total = 0
    for mu, gens in P.items():
        H = homology(E, mu, gens); f = {k: v[0] for k, v in H.items() if v[0]}; total += sum(f.values())
        if len(f) > 1: two.append((mu, f))
        T |= {p for v in H.values() for x in v[1] for p in primes(x)}
    two.sort(key=lambda w: (sum(w[0]), w[0]))
    return name, len(V), len(E), len(P), two, sorted(T), total, V, E

if __name__ == '__main__':
    t = time.time()
    if sys.argv[1] == 'list': jobs = list(the_list().items())
    else: jobs = [(f'critical {i}', G) for i, G in enumerate(pickle.load(open('critical.pkl', 'rb')))]
    jobs.sort(key=lambda a: -a[1].number_of_edges()); out = []
    with Pool(4) as pool: out = list(pool.imap_unordered(job, jobs))
    out.sort(key=lambda r: (r[1], r[2], r[0])); ok = True
    for name, n, m, w, two, T, total, V, E in out:
        good = (not two) if sys.argv[1] == 'list' else bool(two); ok &= good
        print(f"{'ok ' if good else 'BAD'} {name}: {n} vertices, {m} edges, {w} basic weights, " + (f"torsion primes {T}" if sys.argv[1] == 'list' else f"edges {E}, weight {two[0][0]}, homology by number of edges {two[0][1]}" if two else 'concentrated in characteristic zero'))
    print(('ALL OK' if ok else 'FAILED') + f': {len(out)} graphs'); print(f'[{time.time()-t:.0f}s]', file=sys.stderr)
