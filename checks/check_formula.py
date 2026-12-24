"""Test Theorem 1 with its dimensions, and the rule for the dog bones D_d used in the proof of Theorem 2.

cycles: for a basic weight mu on C_n with N = sum(mu), homology sits at round(N/3) edges, dimension 2 if 3 | N, else 1.
bones:  dog bone with branch distance d, all end weights 1: two degrees if and only if the inner weights sum to 0 mod 3.

usage: check_formula.py cycles|bones <smallest n> <largest n>"""
import sys, time
import networkx as nx
from granular import weights
t = time.time(); mode, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
for n in range(a, b + 1):
    if mode == 'cycles':
        k = 0
        for mu, h in weights(nx.cycle_graph(n)):
            N = sum(mu.values()); assert h == {(N + 1) // 3: 2 if N % 3 == 0 else 1}, (mu, h); k += 1
        assert k == 2 ** n; print(f'C_{n}: all {k} basic weights match [{time.time()-t:.0f}s]', flush=True)
    else:
        G = nx.path_graph(n + 1); G.add_edges_from([(0, 'a'), (0, 'b'), (n, 'c'), (n, 'e')]); seen = 0
        for mu, h in weights(G):
            if mu[0] != 1 or mu[n] != 1: continue
            s = sum(mu[i] for i in range(1, n)); assert (len(h) > 1) == (s % 3 == 0), (mu, h); seen += 1
        assert seen == 2 ** (n - 1); print(f'dog bone {n}: all {seen} inner weights match [{time.time()-t:.0f}s]', flush=True)
