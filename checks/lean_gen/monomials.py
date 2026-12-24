"""The differential on the monomials of a word. Letters: ('C', w), ('E', a, b), ('V', p); the first letter is the outermost one. A monomial
is a bit mask: bit i for the letter i. A weight is coded with four bits for each vertex."""
from collections import defaultdict
def monos(L, n):
    """weight code -> list of (mask)."""
    P = {0: [0]}
    for i in range(len(L) - 1, -1, -1):
        w = sum(1 << 4 * v for v in L[i][1:]); Q = defaultdict(list)
        for x, l in P.items(): Q[x] += l; Q[x + w] += [m | 1 << i for m in l]
        P = Q
    return P
def ann(L, v, m, i=0):
    """contraction with v of the monomial m of the word L[i:]; dictionary."""
    if i == len(L): return {}
    l = L[i]; r = ann(L, v, m & ~(1 << i), i + 1)
    if m >> i & 1:
        if l[0] == 'V' and l[1] == v: return {m & ~(1 << i): 1}
        s = 1 if l[0] == 'C' else -1
        return {k | 1 << i: s * c for k, c in r.items()}
    if l[0] == 'V' and l[1] == v: return {}
    return r
def addto(R, S, c=1):
    for k, a in S.items():
        R[k] = R.get(k, 0) + c * a
        if R[k] == 0: del R[k]
def annT(L, v, T, i):
    R = {}
    for m, c in T.items(): addto(R, ann(L, v, m, i), c)
    return R
def d(L, m, i=0):
    if i == len(L): return {}
    l = L[i]; b = m >> i & 1; m0 = m & ~(1 << i); r = d(L, m0, i + 1)
    if b: return {k | 1 << i: (c if l[0] == 'C' else -c) for k, c in r.items()}
    if l[0] == 'V': return r
    e = ann(L, l[1], m0, i + 1) if l[0] == 'C' else annT(L, l[1], ann(L, l[2], m0, i + 1), i + 1)
    R = dict(r); addto(R, {k | 1 << i: c for k, c in e.items()}); return R
def deg(L, m): return sum(1 for i, l in enumerate(L) if m >> i & 1 and l[0] != 'C')
