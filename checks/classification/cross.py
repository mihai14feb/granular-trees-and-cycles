"""Run program B on the list and on the critical graphs and compare with program A (all weights, two primes).

Before: g++ -O2 -o homology_full homology_full.cpp, and python complete.py, which writes critical.pkl."""
import pickle, subprocess, sys, warnings; warnings.filterwarnings('ignore')
import networkx as nx
from concurrent.futures import ThreadPoolExecutor
from graphs import the_list
def line(name, G):
    G = nx.convert_node_labels_to_integers(G, ordering='sorted'); return f"{name};{len(G)};" + ','.join(f'{a}-{b}' for a, b in G.edges())
L = [line(k, G) for k, G in the_list().items()]; C = [line(f'critical {i}', G) for i, G in enumerate(pickle.load(open('critical.pkl', 'rb')))]
def run(a):
    p, l = a; r = subprocess.run(['./homology_full', str(p)], input=l + '\n', capture_output=True, text=True); assert r.returncode == 0, r.stdout; return p, l, r.stdout.strip().split(';')
jobs = [(p, l) for p in (5, 2147483647) for l in sorted(L + C, key=lambda l: -l.count('-') - int(l.split(';')[1]))]
bad = 0; tot = {}
with ThreadPoolExecutor(4) as ex:
    for p, l, (name, w, two, total, first) in ex.map(run, jobs):
        crit = name.startswith('critical'); ok = (int(two) > 0) == crit; bad += not ok; tot.setdefault(name, set()).add((two, total))
        if not ok: print('MISMATCH', p, name, two, first)
print(f'program B, primes 5 and 2^31-1, all weights: {len(L)} graphs of the list concentrated, {len(C)} critical graphs not concentrated,', 'mismatches', bad)
print('graphs whose dimensions differ between the two primes:', [k for k, v in tot.items() if len(v) > 1])
