"""Remark 4: over the field with p elements the star with 2p - 1 leaves is not granular, and smaller stars are.

usage: check_char_p.py"""
import networkx as nx
import granular
for p in (2, 3):
    granular.P = p
    for a in range(1, 2 * p):
        bad = granular.bad_weight(nx.star_graph(a))
        assert (bad is not None) == (a == 2 * p - 1)
        print(f'characteristic {p}, star with {a} leaves:', 'granular' if bad is None else f'not granular, weight {bad[0]}, homology by number of edges {bad[1]}')
