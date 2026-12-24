"""Total homology of cycles (Theorem 13): the dimension is 2^n L_n + (2^n - 4 (-1)^n) / 3, with Lucas numbers L_n.

1. Exact ranks over the rational numbers, directly from the Chevalley-Eilenberg formula, for n = 3, ..., 6.
2. The sum of the absolute values of the Euler characteristics, that is, of the coefficients of
   prod (1 - z_i) (1 - z_i z_{i+1}), for n = 3, ..., 9. Every coefficient is compared with the trace in the proof.
3. The row sums of OEIS A360572 (Betti numbers of cycles, computed by S. J. Bevins) for n = 3, ..., 8.
"""
import itertools

import networkx as nx

from check_exact import homology

OEIS = {
    3: [1, 3, 8, 12, 8, 3, 1],
    4: [1, 4, 14, 25, 28, 25, 14, 4, 1],
    5: [1, 5, 20, 41, 70, 90, 70, 41, 20, 5, 1],
    6: [1, 6, 27, 68, 146, 219, 238, 219, 146, 68, 27, 6, 1],
    7: [1, 7, 35, 105, 259, 449, 644, 756, 644, 449, 259, 105, 35, 7, 1],
    8: [1, 8, 44, 152, 422, 857, 1476, 2012, 2172, 2012, 1476, 857, 422, 152, 44, 8, 1],
}
MATRICES = [(1, 0, 0, 0), (-1, -1, 1, 0), (0, 1, -1, -1), (0, 0, 0, 1)]


def formula(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    q, r = divmod(2 ** n - 4 * (-1) ** n, 3)
    assert r == 0
    return 2 ** n * a + q


def euler_characteristics(n):
    """Coefficients of prod (1 - z_i) (1 - z_i z_{i+1}); the exponent vector is encoded in base 4."""
    poly = {0: 1}
    for shift in [4 ** i for i in range(n)] + [4 ** i + 4 ** ((i + 1) % n) for i in range(n)]:
        new = dict(poly)
        for exponent, c in poly.items():
            new[exponent + shift] = new.get(exponent + shift, 0) - c
        poly = new
    return poly


def trace(word):
    a, b, c, d = 1, 0, 0, 1
    for letter in word:
        p, q, r, s = MATRICES[letter]
        a, b, c, d = a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s
    return a + d


for n in range(3, 10):
    chi = euler_characteristics(n)
    for word in itertools.product(range(4), repeat=n):
        assert trace(word) == chi.get(sum(m * 4 ** i for i, m in enumerate(word)), 0)
    total = formula(n)
    assert sum(map(abs, chi.values())) == total
    done = ["Euler characteristics"]
    if n in OEIS:
        assert sum(OEIS[n]) == total
        done.append("OEIS A360572")
    if n <= 6:
        betti = {}
        for piece in homology(nx.cycle_graph(n)).values():
            for k, h in piece.items():
                betti[k] = betti.get(k, 0) + h
        assert sum(betti.values()) == total
        assert [betti.get(k, 0) for k in range(2 * n + 1)] == OEIS[n]
        done.append("exact ranks")
    print(f"n = {n}: total dimension {total}, confirmed by {', '.join(done)}")
