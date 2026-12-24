"""Compare the lists in lean/Granular/SearchData.lean and Basis.lean with graphs.py and with the figure in the paper."""
import os, re, sys
import networkx as nx
from graphs import the_list, reduced, Iso
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'); LEAN = os.path.join(ROOT, 'lean', 'Granular')
sys.path.insert(1, os.path.join(ROOT, 'paper', 'src'))
import importlib.util
spec = importlib.util.spec_from_file_location('figure', os.path.join(ROOT, 'paper', 'src', 'graphs.py')); figure = importlib.util.module_from_spec(spec); spec.loader.exec_module(figure)

def graph(n, m):
    """The graph with the vertices 0, ..., n - 1 and the adjacency matrix m, 16 bits for each row."""
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((i, j) for i in range(n) for j in range(n) if m >> (16 * i + j) & 1); return G
def read(file, name, pattern):
    s = open(os.path.join(LEAN, file), encoding='utf-8').read(); i = s.index('def ' + name + ' '); return [graph(int(a), int(b)) for a, b in re.findall(pattern, s[i:s.find('\n\n', i)])]
def same(A, B):
    S = Iso(); T = Iso()
    for H in A: S.add(H)
    for H in B: T.add(H)
    return len(A) == len(S) == len(T) == len(B) and all(S.find(H) is not None for H in T)

base = read('SearchData.lean', 'baseGraphs', r'\((\d+), (\d+)\)'); forb = read('SearchData.lean', 'forbidden', r'\((\d+), (\d+)\)')
entries = [H for i in range(1, 7) for H in read('SearchData.lean', f'part{i}', r'⟨(\d+), (\d+),')]; table = read('Basis.lean', 'granTable', r'⟨\d+, (\d+), (\d+),')
R = list(the_list().values()) + [nx.cycle_graph(3), nx.cycle_graph(4)]
print('base graphs in Lean', len(base), 'same as graphs.py:', same(base, R), 'same as the figure:', same(base, [nx.convert_node_labels_to_integers(G) for _, G, _ in figure.the_graphs()]))
print('forbidden graphs in Lean', len(forb), 'numbers of vertices', sorted({len(H) for H in forb}))
is_reduced = lambda H: reduced(H) if any(d != 2 for _, d in H.degree()) else len(H) <= 4
print('graphs in the search', len(entries), 'reduced', sum(map(is_reduced, entries)), 'these are the base graphs:', same([H for H in entries if is_reduced(H)], base))
print('graphs with certificates', len(table), 'without the empty graph', sum(len(H) > 0 for H in table))
