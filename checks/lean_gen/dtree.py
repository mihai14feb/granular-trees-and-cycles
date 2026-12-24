"""Decision trees for the neighbourhoods of a new vertex, and a check of the search result."""
import sys, pickle
from search import *
sys.setrecursionlimit(10000)
def tree(n, T, viol, kids):
    """T: traps (mask, value, ...). Leaves: ('bad', i), ('none',) if no neighbour can meet viol, ('kid', N)."""
    V = set(viol) if viol else set(range(n)); kids = set(kids); count = 0
    def rec(yes, no, tr):
        nonlocal count
        count += 1
        for i in tr:
            m, v = T[i][0], T[i][1]
            if m & ~(yes | no) == 0 and m & yes == v: return ('bad', i)
        if all(no >> i & 1 for i in V): return ('none',)
        free = [i for i in range(n) if not (yes | no) >> i & 1]
        if not free: assert yes in kids, (yes, viol); return ('kid', yes)
        tr = [i for i in tr if T[i][0] & no & T[i][1] == 0 and T[i][0] & yes & ~T[i][1] == 0]
        # the bit that settles most: prefer short remaining traps
        sc = {i: 0.0 for i in free}
        for i in tr:
            r = T[i][0] & ~(yes | no); w = 4.0 ** -bin(r).count('1')
            for b in free:
                if r >> b & 1: sc[b] += w
        for b in free:
            if b in V and not (yes & sum(1 << x for x in V)): sc[b] += 0.02
        b = max(free, key=lambda i: sc[i]); return ('ask', b, rec(yes, no | 1 << b, tr), rec(yes | 1 << b, no, tr))
    t = rec(0, 0, list(range(len(T)))); return t, count
if __name__ == '__main__':
    A, res = pickle.load(open('states.pkl', 'rb')); R = Iso()
    for k, G in the_list().items(): R.add(G)
    R.add(nx.cycle_graph(3)); R.add(nx.cycle_graph(4)); seen = Iso(); used = Iso(); tot = 0
    for g, (F, st) in res.items():
        c = 0; bad = 0
        for n in st:
            for H, v, ch, T in st[n]:
                if v is None: seen.add(H); assert R.find(H) is not None, sorted(H.edges())
                t, k = tree(n, T, v, ch); c += k
                def walk(t):
                    global bad
                    if t[0] == 'ask': walk(t[2]); walk(t[3])
                    if t[0] == 'bad': used.add(F[T[t[1]][2]])
                walk(t)
        tot += c; print('g', g, 'tree nodes', c, flush=True)
    print('nodes in total', tot, 'reduced graphs found', len(seen), 'of', len(R), 'forbidden graphs used', len(used), {n: sum(len(H) == n for H in used) for n in range(3, 13)})
