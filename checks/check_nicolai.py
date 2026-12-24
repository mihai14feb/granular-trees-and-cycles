"""Check of Corollary 15: ground states of the periodic Nicolai model for each number of fermions.

The Hamiltonian H = Q Q* + Q* Q with Q = sum_i c_(2i-1) c*_(2i) c_(2i+1) on 2n sites is built from fermionic operators with the
usual (Jordan-Wigner) signs and diagonalized for every number of fermions. The number of zero eigenvalues is compared with the
coefficients in Theorem 14. This does not use homology or weights.

Usage: python check_nicolai.py [NMAX]     (default 6, that is, up to 12 sites)
"""
import sys
from itertools import combinations
from math import comb

import numpy as np

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6


def annihilate(j, s, sign):
    return None if not s >> j & 1 else (s ^ (1 << j), sign * (-1) ** bin(s & ((1 << j) - 1)).count("1"))


def create(j, s, sign):
    return None if s >> j & 1 else (s | (1 << j), sign * (-1) ** bin(s & ((1 << j) - 1)).count("1"))


def supercharge(sites, f):
    """Matrix of Q from the states with f fermions to those with f - 1 fermions."""
    def states(k):
        return [sum(1 << j for j in c) for c in combinations(range(sites), k)] if 0 <= k <= sites else []
    src, dst = states(f), {s: i for i, s in enumerate(states(f - 1))}
    q = np.zeros((len(dst), len(src)))
    for col, s in enumerate(src):
        for i in range(0, sites, 2):                                    # sites 2i-1, 2i, 2i+1 are i, i+1, i+2 counted from 0
            x = annihilate((i + 2) % sites, s, 1)
            x = x and create(i + 1, *x)
            x = x and annihilate(i, *x)
            if x:
                q[dst[x[0]], col] += x[1]
    return q


def formula(n):
    def add(a, b):
        m = max(len(a), len(b))
        return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m)]

    def mul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] += x * y
        return r
    s, t = [2], [1, 0, 1]
    for _ in range(n - 1):
        s, t = t, add(mul([1, 0, 1], t), mul([0, 1, 2, 1], s))
    r = t + [0] * (2 * n + 1 - len(t))
    for k in range(n + 1):
        m = n + k
        r[m - (m + 1) // 3] += comb(n, k) * (-1 if m % 3 == 0 else 1)
    return r


ok = True
for n in range(3, NMAX + 1):
    q = {f: supercharge(2 * n, f) for f in range(2 * n + 2)}
    count, gap = [], []
    for f in range(2 * n + 1):
        e = np.linalg.eigvalsh(q[f + 1] @ q[f + 1].T + q[f].T @ q[f])
        count.append(int((e < 1e-8).sum()))
        gap.extend(e[e >= 1e-8][:1])
    good = count == formula(n)
    ok &= good
    print(f"{2 * n} sites: ground states by number of fermions {count}, total {sum(count)}, "
          f"smallest nonzero energy {min(gap):.4f}, equals the formula: {good}")
print("ALL OK" if ok else "FAILED")
