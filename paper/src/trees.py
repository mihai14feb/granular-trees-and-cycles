"""Draws trees.svg: four trees with their vertices of degree at least three in black."""
import os
items = [
    ("one branch vertex", "granular", [(0, 0), (1, .7), (1, -.7), (1.0, 0), (2, 0), (-1, 0), (-2, 0)],
     [(0, 1), (0, 2), (0, 3), (3, 4), (0, 5), (5, 6)], [0]),
    ("distance 2", "granular", [(-1, 0), (0, 0), (1, 0), (-2, .7), (-2, -.7), (2, .7), (2, 0), (2, -.7)],
     [(0, 1), (1, 2), (0, 3), (0, 4), (2, 5), (2, 6), (2, 7)], [0, 2]),
    ("distance 1", "not granular", [(-.5, 0), (.5, 0), (-1.5, .7), (-1.5, -.7), (1.5, .7), (1.5, -.7)],
     [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)], [0, 1]),
    ("distance 3", "not granular", [(-1.5, 0), (-.5, 0), (.5, 0), (1.5, 0), (-2.4, .7), (-2.4, -.7), (2.4, .7), (2.4, -.7)],
     [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (3, 6), (3, 7)], [0, 3]),
]
W, S = 190, 30
out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W*4} 118" width="{W*4}" height="118">']
for k, (cap, verdict, pts, edges, big) in enumerate(items):
    P = [(W * k + W / 2 + S * x, 40 - S * y) for x, y in pts]
    for a, b in edges:
        out.append(f'<line x1="{P[a][0]:.1f}" y1="{P[a][1]:.1f}" x2="{P[b][0]:.1f}" y2="{P[b][1]:.1f}" stroke="#444" stroke-width="1.5"/>')
    for i, (x, y) in enumerate(P):
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="4.4" fill="{"#111" if i in big else "white"}" stroke="#222" stroke-width="1.3"/>')
    col = "#1b6e3c" if verdict == "granular" else "#a3261f"
    out.append(f'<text x="{W*k+W/2}" y="91" text-anchor="middle" font-family="New Computer Modern" font-size="14">{cap}</text>')
    out.append(f'<text x="{W*k+W/2}" y="109" text-anchor="middle" font-family="New Computer Modern" font-size="14" fill="{col}">{verdict}</text>')
out.append('</svg>')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'trees.svg'), 'w', encoding='utf-8', newline='\n').write('\n'.join(out) + '\n')
