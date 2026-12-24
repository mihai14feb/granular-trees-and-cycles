"""Checks of the Poincare polynomials of cycles (Theorem 14) and of the transfer matrices behind them.

1. For every weight of the cycle with n = 3, ..., NW vertices and of the path with n = 1, ..., NW vertices the homology is
   computed from ranks modulo a large prime and compared with the product of transfer matrices.
2. The sum over all weights is compared with the closed formula for n <= 40, as polynomials with integer coefficients.
3. For n = 3, ..., 8 the formula is compared with the rows of OEIS A360572 (computed by S. J. Bevins).

Usage: python check_poincare.py [NW]     (default 5)
"""
import sys
from itertools import combinations, product
from math import comb

P = 2**31 - 1
NW = int(sys.argv[1]) if len(sys.argv) > 1 else 5


# ---------------------------------------------------------------- homology, directly from the differential
def rank(rows):
    piv = {}
    r = 0
    for row in rows:
        row = dict(row)
        while row:
            c = max(row)
            if c not in piv:
                inv = pow(row[c], P - 2, P)
                piv[c] = {k: v * inv % P for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in piv[c].items():
                w = (row.get(k, 0) - f * v) % P
                if w:
                    row[k] = w
                else:
                    row.pop(k, None)
    return r


def betti_by_weight(n, edges):
    """Dictionary weight -> {degree: dimension of the homology}; only nonzero dimensions."""
    g = n + len(edges)                       # generators: vertices 0..n-1, then the edges
    wt = [tuple(int(i == v) for i in range(n)) for v in range(n)] + [tuple((u == i) + (v == i) for i in range(n)) for u, v in edges]
    pieces = {}
    for k in range(g + 1):
        for s in combinations(range(g), k):
            mu = tuple(sum(wt[x][i] for x in s) for i in range(n))
            pieces.setdefault(mu, {}).setdefault(k, []).append(s)

    def d(s):
        out = {}
        for j, (u, v) in enumerate(edges):
            if u in s and v in s and n + j not in s:
                a, b = sorted((s.index(u), s.index(v)))
                rest = [x for x in s if x not in (u, v)]
                pos = sum(x < n + j for x in rest)
                sign = (-1) ** (a + b + 1 + pos) * (1 if s.index(u) < s.index(v) else -1)
                t = tuple(sorted(rest + [n + j]))
                out[t] = (out.get(t, 0) + sign) % P
        return {t: c for t, c in out.items() if c}

    res = {}
    for mu, by in pieces.items():
        rk = {k: rank([d(s) for s in by[k]]) for k in by}
        res[mu] = {k: h for k in by if (h := len(by[k]) - rk[k] - rk.get(k + 1, 0))}
    return res


# ---------------------------------------------------------------- polynomials (coefficient lists) and matrices
def add(a, b):
    m = max(len(a), len(b))
    r = [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)]
    while r and r[-1] == 0:
        r.pop()
    return r


def mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return add(r, [])


def mat(A, B):
    R = [[[] for _ in range(3)] for _ in range(3)]
    for i, j, k in product(range(3), repeat=3):
        R[i][k] = add(R[i][k], mul(A[i][j], B[j][k]))
    return R


def z(k, c=1):
    return [0] * k + [c]


L = [[[z(0), [], []], [[], [], []], [z(0), [], []]],
     [[[], [], z(1)], [z(0), [], []], [[], z(1), []]],
     [[[], z(2), []], [[], [], z(1)], [z(1), [], []]],
     [[[], [], []], [[], z(2), []], [[], z(2), []]]]
I = [[z(0) if i == j else [] for j in range(3)] for i in range(3)]
M = [[add(add(L[0][i][j], L[1][i][j]), add(L[2][i][j], L[3][i][j])) for j in range(3)] for i in range(3)]


def word(mu):
    R = I
    for m in mu:
        R = mat(R, L[m])
    return R


def trace(A):
    return add(add(A[0][0], A[1][1]), A[2][2])


def corr(N):
    return z(N - (N + 1) // 3, -1 if N % 3 == 0 else 1)


def poly(h):
    r = []
    for k, c in h.items():
        r = add(r, z(k, c))
    return r


def formula(n):
    S = [z(0, 2), [1, 0, 1]]
    while len(S) <= n:
        S.append(add(mul([1, 0, 1], S[-1]), mul([0, 1, 2, 1], S[-2])))
    r = S[n]
    for k in range(n + 1):
        r = add(r, mul([comb(n, k)], corr(n + k)))
    return r


ok = True
for n in range(1, NW + 1):
    h = betti_by_weight(n, [(i, i + 1) for i in range(n - 1)])
    bad = 0
    for mu in product(range(4), repeat=n):
        W = word(mu)
        bad += poly(h.get(mu, {})) != add(W[0][0], W[0][2])
    bad += sum(1 for mu, x in h.items() if x and max(mu) > 3)
    ok &= not bad
    print(f"path  n={n}: {4 ** n} weights, {bad} differences", flush=True)
for n in range(3, NW + 1):
    h = betti_by_weight(n, [(i, (i + 1) % n) for i in range(n)])
    bad = 0
    for mu in product(range(4), repeat=n):
        t = trace(word(mu))
        if all(m in (1, 2) for m in mu):
            t = add(t, corr(sum(mu)))
        bad += poly(h.get(mu, {})) != t
    bad += sum(1 for mu, x in h.items() if x and max(mu) > 3)
    tot = []
    for x in h.values():
        tot = add(tot, poly(x))
    same = tot == formula(n)
    ok &= not bad and same
    print(f"cycle n={n}: {4 ** n} weights, {bad} differences; sum over the weights equals the formula: {same}", flush=True)
R, good = I, True
for n in range(1, 41):
    R = mat(R, M)
    t = trace(R)
    for k in range(n + 1):
        t = add(t, mul([comb(n, k)], corr(n + k)))
    good &= t == formula(n) and t == t[::-1] and len(t) == 2 * n + 1
print("trace of the n-th power plus corrections equals the formula, palindromic of degree 2n, n <= 40:", good)
ok &= good
OEIS = {
    3: [1, 3, 8, 12, 8, 3, 1],
    4: [1, 4, 14, 25, 28, 25, 14, 4, 1],
    5: [1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1],
    6: [1, 6, 27, 68, 146, 219, 238, 219, 146, 68, 27, 6, 1],
    7: [1, 7, 35, 105, 259, 449, 644, 756, 644, 449, 259, 105, 35, 7, 1],
    8: [1, 8, 44, 152, 422, 857, 1476, 2012, 2172, 2012, 1476, 857, 422, 152, 44, 8, 1],
}
for n in range(3, 9):
    print(f"n={n}: {formula(n)}, total {sum(formula(n))}, equals the row of A360572: {formula(n) == OEIS[n]}")
    ok &= formula(n) == OEIS[n]
print("ALL OK" if ok else "FAILED")
