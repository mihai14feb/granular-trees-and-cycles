#set document(title: "Granular trees and cycles: Lie algebra homology and exact ground-state degeneracy of the periodic Nicolai model", author: "Constantin Mihai-Valentin", keywords: ("Lie algebra homology", "supersymmetric lattice models", "Nicolai model", "ground-state degeneracy", "transfer matrices", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(body) = block(above: 0.8em, below: 1.1em)[_Proof._ #body #h(1fr) $square$]
#let Ext = $Lambda$
#let con = $iota$
#let shift(k) = $[#k]$

#align(center)[
  #text(size: 15.5pt, weight: "bold")[Granular trees and cycles: Lie algebra homology \ and exact ground-state degeneracy \ of the periodic Nicolai model]
  #v(0.3em)
  On Problems 6.1 and 6.2 and Conjecture 6.3 of Hanlon, Moon and Park, arXiv:2612.37901
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 24 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/granular-trees-and-cycles")[github.com/mihai14feb/granular-trees-and-cycles]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* The two-step nilpotent Lie algebra of a graph has a basis consisting of the vertices and the edges, and the bracket of two adjacent vertices is the edge between them. Its homology splits into pieces indexed by weights. A graph is called granular if every piece lives in a single degree. Hanlon, Moon and Park conjectured that cycles are granular and asked which forests, and more generally which graphs, are granular. We prove the conjecture over every field, and we answer the question over fields of characteristic zero. A forest is granular if and only if any two vertices of degree at least three in the same component are at distance two. A connected graph with a cycle is granular if and only if it arises from one of 39 small graphs by lengthening certain edges to paths. We also determine the total dimension of the homology for cycles; it is $2^n L_n + (2^n - 4 (-1)^n) \/ 3$, where $L_n$ is the $n$-th Lucas number, and we give a closed formula for the dimension in every degree. As an application to supersymmetric lattice models, this determines the ground-state degeneracy of the periodic Nicolai model on $2 n$ sites, $n >= 3$, exactly and in every sector of fixed fermion number. These results are verified in Lean 4.

  *Keywords.* Lie algebra homology, supersymmetric lattice models, Nicolai model, ground-state degeneracy, transfer matrices, formal verification in Lean 4.
]

= The question and the results

Let $G$ be a finite simple graph with vertex set $V$ and edge set $E$, and let $K$ be a field. The Lie algebra $frak(g)(G)$ has the basis ${x_v : v in V} union {y_e : e in E}$. If $e$ is an edge with ends $u$ and $v$, the bracket of $x_u$ and $x_v$ is $plus.minus y_e$, with a sign given by a fixed orientation of $e$. All other brackets of basis elements are zero. These algebras go back to @dani. Their homology is computed by the exterior algebra $Ext(G)$ on the basis, with the Chevalley–Eilenberg differential. For $frak(g)(G)$ this differential is, up to a global sign,
$ d = sum_(e = u v) y_e con_u con_v, $
where $con_v$ is the contraction with the coordinate of $x_v$. In words, $d$ removes the two ends of an edge and adds the edge. Another orientation of $e$ only replaces $y_e$ by $-y_e$.

A monomial is given by a set $S$ of vertices and a set $F$ of edges. Its _degree_ is $|S| + |F|$, and its _weight_ is the function $mu : V -> ZZ$ with $mu_v = [v in S] + deg_F (v)$. The differential preserves the weight, so $Ext(G)$ is the direct sum of complexes $Ext^mu (G)$. Following @hmp, $G$ is _granular_ if for every $mu$ the homology of $Ext^mu (G)$ is nonzero in at most one degree. Conjecture 6.3 of @hmp says that cycles are granular, Problem 6.1 asks which trees, and by extension which forests, are granular, and Problem 6.2 asks the same for all graphs.

The following was known. Trees with at most one vertex of degree at least three, called spider graphs in @hmp, are granular (Theorem 3.2 there). A recursion for the Betti numbers of paths was proved by La, Schoutens and Shadrin @la, in the language of the Nicolai model (see Section 8); explicit formulas are in @aldi. The Betti numbers of stars, in characteristic zero, are in @aldi24. The authors of @hmp confirmed the conjecture for cycles with up to 8 vertices. They also observed that the third tree in the figure below is not granular, and found by computer a granular tree with two vertices of degree at least three.

#stmt("Theorem 1")[Over every field, all cycles $C_n$, $n >= 3$, are granular. If $mu_v in {1, 2}$ for all $v$ and $N = sum_v mu_v$, then the homology of $Ext^mu (C_n)$ lies in the part spanned by the monomials with $floor((N+1) \/ 3)$ edges. Its dimension is $2$ if $3$ divides $N$, and $1$ otherwise.]

#stmt("Theorem 2")[Let $K$ have characteristic zero. A forest is granular if and only if any two different vertices of degree at least three in the same component are at distance two.]

In a tree, three vertices at pairwise distance two have a common neighbour. If the three have degree at least three, so does the common neighbour, and it is at distance one from them. So the theorem takes the following form for trees.

#stmt("Corollary 3")[Let $K$ have characteristic zero. A tree is granular if and only if it has at most one vertex of degree at least three, or exactly two such vertices and their distance is two.]

#v(0.3em)
#align(center, image("trees.svg", width: 96%))

The necessity of the condition in Theorem 2 holds over every field. The other direction needs an assumption on the characteristic.

#stmt("Remark 4")[If $K$ has characteristic $p > 0$, the star with $2p - 1$ leaves is not granular. Take weight $1$ at the leaves and $p$ at the centre $u$. Let $A_j$ be the span of the monomials in which $j$ of the $2p-1$ leaves are covered by their edge and the others by their own variable. The complex is $x_u A_(p-1) -> A_p$. Both spaces have dimension $binom(2p-1, p)$, and the sum of all monomials of $A_(p-1)$, with suitable signs, is mapped to $p$ times a sum, that is, to zero. So there is homology in two degrees. For $p = 2$ this is the star with three leaves.]

The total dimension of the homology for cycles is given in Theorem 13, and the dimension in each degree in Theorem 14. The answer for all graphs is Theorem 16 in Section 9; it extends Theorem 2 to graphs with cycles.

= Two tools

We write $X shift(s)$ for a complex $X$ with all degrees raised by $s$. The signs of differentials in shifted complexes play no role. We call a complex _concentrated_ if its homology is nonzero in at most one degree.

*Elimination.* Let a complex be a direct sum of graded spaces $A plus.o B plus.o R$, and write $d_(Q P)$ for the component of $d$ from $P$ to $Q$. If $d_(B A)$ is bijective, then the complex has the same homology as $R$ with the differential $d_(R R) - d_(R A) d_(B A)^(-1) d_(B R)$. In particular, if $d_(B R) = 0$ or $d_(R A) = 0$, the differential on $R$ is just $d_(R R)$. We say that $A$ and $B$ _cancel_.

*Local states.* Suppose that $G$ arises from a graph $H$ by adding some vertices and edges. We write $Ext^mu (G)$ as a direct sum of spaces $m dot Ext^nu (H)$, where $m$ runs over the monomials in the new generators that have the right weight at the new vertices, and $nu$ is $mu$ minus the weight of $m$ at the old vertices. The $m$ are called _local states_. The differential of $H$ acts on each summand up to sign. The other components of $d$ change $m$. An edge between two new vertices gives a map $plus.minus 1$, and an edge from a new vertex to an old vertex $a$ gives $plus.minus con_a$. Each of these signs depends only on the states involved, because $m$ stands on the left.

#stmt("Lemma 5 (extreme weights)")[If $mu_v = 0$, then $Ext^mu (G) = Ext^mu (G - v)$. If $mu_v = deg(v) + 1$, then $Ext^mu (G)$ is $Ext^nu (G - v)$ with a shift, where $nu_u = mu_u - 1$ for the neighbours $u$ of $v$ and $nu_u = mu_u$ otherwise. If $mu_v < 0$ or $mu_v > deg(v) + 1$, then $Ext^mu (G) = 0$.]
#proof[In the first case $x_v$ and all edges at $v$ are absent, and in the second case all are present. In both cases the edges at $v$ contribute nothing to $d$.]

So an induced subgraph of a granular graph is granular. Moreover, $G$ is granular if all graphs $G - v$ are granular and $Ext^mu (G)$ is concentrated for every _basic_ weight, that is, for $1 <= mu_v <= deg(v)$ at every $v$.

= Paths inside a graph

The three lemmas of this section hold over every field. The new vertices are always written with their local states.

#stmt("Lemma 6 (splitting)")[Let $w$ be a vertex of degree 2 with neighbours $a != b$ and $mu_w = 2$. Let $G'$ be the graph in which $w$ is replaced by two adjacent vertices $w_1, w_2$ of weight 1, with $w_1$ joined to $a$ and $w_2$ joined to $b$. Then $Ext^mu (G)$ and $Ext^(mu') (G')$ have isomorphic homology in every degree.]
#proof[Let $e = a w_1$, $g = w_1 w_2$, $f = w_2 b$, and write $x_1, x_2$ for the variables of $w_1, w_2$. The local states of $G'$ are
$ x_1 x_2, quad y_g, quad x_1 y_f, quad y_e x_2, quad y_e y_f. $
The map $x_1 x_2 -> y_g$ is $plus.minus 1$, and no other state is mapped to $y_g$. So these two states cancel, and the other three remain with the maps between them. The edge $w_1 w_2$ does not contribute to these maps, since $x_1$ and $x_2$ do not occur together. Replacing $x_1$ and $x_2$ by $x_w$, and $e, f$ by the edges $a w, w b$, turns the three states into $x_w y_f$, $y_e x_w$, $y_e y_f$. These are the local states of $G$, with the same maps.]

#stmt("Lemma 7 (period three)")[Let $a$ and $b$ be different non-adjacent vertices, joined by a path $a - p - q - r - b$ whose inner vertices have degree 2 and weight 1. Let $G''$ be the graph with $p, q, r$ removed and the edge $a b$ added. Then the homology of $Ext^mu (G)$ is that of $Ext^mu (G'')$, shifted by two degrees; the number of edges goes up by one.]
#proof[By Lemma 6 we may replace $q$ and $r$ by one vertex $s$ of weight 2. Let $e = a p$, $g = p s$, $f = s b$. The local states are
$ x_p x_s y_f, quad y_g y_f, quad y_g x_s, quad y_e x_s y_f. $
The map $x_p x_s y_f -> y_g y_f$ is $plus.minus 1$, and these two states cancel. The states $y_g x_s$ and $y_e x_s y_f$ remain. There is no direct map between them, but the elimination creates one. It is the composite of $y_g x_s -> y_g y_f$, which is $plus.minus con_b$, and $x_p x_s y_f -> y_e x_s y_f$, which is $plus.minus con_a$. So it is $plus.minus con_a con_b$ with a constant sign, the map that belongs to an edge $a b$. The state $y_g x_s$ has no weight at $a$ and $b$ and stands for "$a b$ absent". The state $y_e x_s y_f$ has weight one at both and stands for "$a b$ present". A constant change of sign in the second state gives $Ext^mu (G'')$, with two generators and one edge more in each monomial.]

#stmt("Lemma 8 (legs)")[Let $x$ be a leaf whose neighbour $z$ has degree 2, let $a$ be the other neighbour of $z$, and let $mu_x = 1$. If $mu_z = 2$, then the homology of $Ext^mu (G)$ is a shift of that of $Ext^mu (G - x - z)$. If $mu_z = 1$, the same holds with $mu_a$ lowered by one.]
#proof[Let $h = x z$ and $g = z a$. For $mu_z = 1$ the local states are $x_x x_z$, $y_h$, $x_x y_g$. The first two cancel, and the third is not mapped to $y_h$. For $mu_z = 2$ they are $y_h x_z$, $x_x x_z y_g$, $y_h y_g$. The last two cancel, and $x_x x_z y_g$ is not mapped to $y_h x_z$. In both cases one state remains.]

#stmt("Proposition 9")[Disjoint unions of paths are granular over every field.]
#proof[We use induction on the number of vertices. By Lemma 5 only basic weights matter. If there is an isolated vertex, there are none. If some component is a single edge $h = u v$, then $mu_u = mu_v = 1$, and the two local states $x_u x_v$ and $y_h$ cancel, so there is no homology. In the remaining case some leaf has a neighbour of degree 2, and Lemma 8 applies.]

= Cycles: proof of Theorem 1

If $mu$ is not basic, Lemma 5 leads to a path, and Proposition 9 applies. Let $mu$ be basic, so $mu_v in {1, 2}$ for all $v$, and let $N = sum_v mu_v$. By Lemma 6 we can split every vertex of weight 2, and we arrive at $C_N$ with all weights 1. As long as $N >= 6$, Lemma 7 replaces $C_N$ by $C_(N-3)$ and lowers the number of edges by one.

It remains to look at $N = 3, 4, 5$ with all weights 1. Then the monomials correspond to the matchings of $C_N$, and the numbers of matchings with $0, 1, 2$ edges are $(1, 3)$, $(1, 4, 2)$ and $(1, 5, 5)$. In all three cases $d$ is injective on the first space, since the empty matching is mapped to the sum of all $plus.minus$ edges.

- $N = 3$: the homology has dimension $3 - 1 = 2$ and lies at one edge.
- $N = 4$: every edge is mapped to $plus.minus$ the perfect matching that contains it, so $d$ is surjective at the end. The homology has dimension $4 - 1 - 2 = 1$ and lies at one edge.
- $N = 5$: join two edges of $C_5$ if they are disjoint. This gives a 5-cycle, whose edges are the matchings with two edges. An element of the kernel of $d$ on the span of the edges is determined by one of its five coefficients, since the graph is connected and all coefficients of $d$ are $plus.minus 1$. So the kernel is the line $d(x_1 x_2 x_3 x_4 x_5)$. The homology is zero at one edge and has dimension $5 - 4 = 1$ at two edges.

Thus the homology lies at $floor((N+1) \/ 3)$ edges for $N = 3, 4, 5$, and then for all $N$. A monomial with $N = sum_v mu_v$ and $j$ edges has degree $N - j$, so the homology is concentrated. #h(1fr) $square$

= Leaves at a vertex

From now on $K$ has characteristic zero. Let $H$ be a graph with a vertex $u$, and let $G$ be $H$ with $a >= 0$ new leaves at $u$, all of weight 1. Each leaf $i$ is in the state $x_i$ or $y_i$, where $y_i$ is the variable of its edge. So the local states form the space $(K^2)^(times.o a)$, and
$ d = plus.minus d_H + E times.o con_u, $
where $E$ sends $x_i$ to $y_i$ and acts as a derivation. Both states are odd, so no further signs occur. This $E$ is the raising operator of $frak(s l)_2$ on the $a$-th tensor power of its two-dimensional representation. Therefore $(K^2)^(times.o a)$ is a direct sum of strings
$ v_0 arrow.r v_1 arrow.r dots.c arrow.r v_p arrow.r 0, quad quad p = a - 2j, quad 0 <= j <= a \/ 2, $
where $v_i$ has $j + i$ leaves in the state $y$. Every $j$ in this range occurs. So $Ext^mu (G)$ is, up to a constant shift by $a$, a direct sum of the complexes
$ plus.o.big_(i = 0)^p v_i dot Ext(H), quad d(v_i omega) = plus.minus v_i dot d omega + v_(i+1) dot con_u omega, $
where $v_i$ counts as weight $j + i$ at $u$ and as degree $0$. We put $m = mu_u$ and $s = m - j$, the weight at $u$ that is left for the string.

In the next two lemmas _copies_ means a direct sum of one or more copies, the homology is given up to the constant shift by $a$, and $nu$ is the restriction of $mu$ to the old vertices.

#stmt("Lemma 10 (star)")[Let $G$ be the disjoint union of $X$ and a star with centre $u$ and $a$ leaves, all of weight 1. The homology of $Ext^mu (G)$ consists of copies of the homology of $Ext^nu (X)$ if $0 <= 2m <= a$, of copies of the same with shift $shift(1)$ if $a + 2 <= 2m <= 2a + 2$, and is zero otherwise.]
#proof[In a string the states at $u$ are $v_s$ and $v_(s-1) x_u$, as far as these $v_i$ exist. If both exist, that is, for $1 <= s <= p$, they cancel. For $s = 0$ only $v_0$ is left, and for $s = p + 1$ only $v_p x_u$. The first case means $j = m$, which is possible for $0 <= 2 m <= a$. The second means $j = a + 1 - m$, which is possible for $a + 2 <= 2m <= 2a + 2$.]

#stmt("Lemma 11 (star joined to a vertex)")[Let $w$ be a vertex of $X$, and let $G$ be $X$ with a new vertex $u$ that is joined to $w$ and has $a$ further leaves, all of weight 1. Let $nu'$ be $nu$ lowered by one at $w$. The homology of $Ext^mu (G)$ consists of
#v(0.2em)
#h(1em) _(low)_ #h(0.4em) copies of $Ext^nu (X)$ and copies of $Ext^(nu') (X) shift(1)$, #h(0.4em) if $2 m <= a + 1$; #linebreak()
#h(1em) _(middle)_ #h(0.4em) copies of $Ext(X^+)$, where $X^+$ is $X$ with a new leaf of weight 1 at $w$, #h(0.4em) if $2 m = a + 2$; #linebreak()
#h(1em) _(high)_ #h(0.4em) copies of $Ext^nu (X) shift(1)$ and copies of $Ext^(nu') (X) shift(2)$, #h(0.4em) if $2 m >= a + 3$. #linebreak()
#v(0.2em)
In the first and the last case one or both kinds may be missing.]
#proof[Let $y$ be the variable of the edge $u w$. In a string the states at $u$ are
$ v_s, quad v_(s-1) x_u, quad v_(s-1) y, quad v_(s-2) x_u y, $
as far as these $v_i$ exist. The maps are $v_(s-1) x_u -> v_s$ and $v_(s-2) x_u y -> v_(s-1) y$, both $plus.minus 1$, and $v_(s-1) x_u -> v_(s-1) y$, which is $plus.minus con_w$. States with $y$ belong to $Ext^(nu') (X)$, the others to $Ext^nu (X)$.

- $s = 0$: only $v_0$ is left. This happens for $j = m$, so it needs $2 m <= a$.
- $s = 1 <= p$: here $v_0 x_u$ and $v_1$ cancel, and $v_0 y$ is left. This happens for $j = m - 1$ and needs $2 m <= a + 1$.
- $s = 1$, $p = 0$: the states $v_0 x_u$ and $v_0 y$ with the map $plus.minus con_w$ form the complex of $X^+$, where $u$ is the new leaf. This happens for $j = m - 1$ and $2 m = a + 2$.
- $2 <= s <= p$: the four states cancel in pairs.
- $s = p + 1 >= 2$: here $v_(p-1) x_u y$ and $v_p y$ cancel, and $v_p x_u$ is left. This happens for $j = a + 1 - m$ and needs $2 m >= a + 3$.
- $s = p + 2$: only $v_p x_u y$ is left. This happens for $j = a + 2 - m$ and needs $2 m >= a + 4$.

For all other $s$ there are no states.]

#stmt("Proposition 12 (double star)")[Let $G$ be the disjoint union of a graph $Z$ and a path $u - w - v$ with $a$ further leaves at $u$ and $b$ further leaves at $v$. If the leaves have weight 1 and $Ext^nu (Z)$ is concentrated, where $nu$ is the restriction of $mu$ to $Z$, then $Ext^mu (G)$ is concentrated.]
#proof[Let $t = mu_w$, and let $kappa$ be the degree of the homology of $Ext^nu (Z)$. If this homology is zero, all complexes below are acyclic. All degrees below are up to a constant that depends only on the leaves and on $mu_v$.

Let $W_i$ be the disjoint union of $Z$ and a star with centre $w$ and $i$ leaves. By Lemma 10 the homology of $W_i$ with weight $t$ at $w$ lies in the following degrees; a dash means that there is none.

#align(center, table(columns: 5, align: center, stroke: none, inset: (x: 11pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [], [$t = 0$], [$t = 1$], [$t = 2$], [$t = 3$],
  table.hline(stroke: 0.4pt),
  [$W_0$], [$kappa$], [$kappa + 1$], [–], [–],
  [$W_1$], [$kappa$], [–], [$kappa + 1$], [–],
  [$W_2$], [$kappa$], [$kappa$], [$kappa + 1$], [$kappa + 1$],
  table.hline(stroke: 0.7pt)))

Let $X$ be $W_0$ with $v$ and its leaves attached to $w$. We apply Lemma 11 at $v$. In the low and in the high case, the homology of $X$ with weight $t$ at $w$ comes from $W_0$ with weight $t$ and from $W_0 shift(1)$ with weight $t - 1$. So it lies in degree $kappa + t$ for $t = 0, 1, 2$ and is zero for other $t$. In the middle case it comes from $W_1$, so it lies in degree $kappa$ for $t = 0$, in degree $kappa + 1$ for $t = 2$, and is zero otherwise. In all cases:

#h(1em) (T) #h(0.3em) the homology of $X$ is concentrated for each $t$, and if it is nonzero for $t - 1$ and for $t$, its degree for $t$ is one higher than its degree for $t - 1$.

Next, $X^+$ is $W_1$ with $v$ and its leaves attached to $w$. In the low and in the high case its homology for $t$ comes from $W_1$ with weight $t$ and from $W_1 shift(1)$ with weight $t - 1$. By the second row of the table at most one of these is nonzero. In the middle case it comes from $W_2$. So the homology of $X^+$ is concentrated for each $t$.

Finally, $G$ is $X$ with $u$ and its leaves attached to $w$. We apply Lemma 11 at $u$. In the middle case the homology comes from $X^+$ and is concentrated. In the low case it comes from $X$ with weight $t$ and from $X shift(1)$ with weight $t - 1$, and by (T) both lie in the same degree. The high case is the same with one more shift.]

= Forests: proof of Theorem 2

*Sufficiency.* Let $F$ be a forest in which any two vertices of degree at least three in the same component are at distance two. We show by induction on the number of vertices that $F$ is granular. Removing a vertex does not destroy the condition: distances in a forest do not change as long as the vertices stay connected, and degrees do not grow. So by Lemma 5 it is enough to consider a basic weight $mu$. Then there are no isolated vertices, and all leaves have weight 1.

If a component is a single edge, there is no homology, as in the proof of Proposition 9. If some leaf has a neighbour of degree 2, we use Lemma 8. Otherwise every leaf is attached to a vertex of degree at least three. Take a longest path in some component. Its ends are leaves; let $u$ and $v$ be their neighbours on the path. Since the path is longest, all neighbours of $u$ except at most one are leaves, and the same holds for $v$. If $u = v$, the longest path has two edges, so the component is a star, and Lemma 10 applies with the induction hypothesis for the rest of $F$. If $u != v$, then $u$ and $v$ are at distance two. Let $w$ be their common neighbour. It is at distance one from $u$, so its degree is 2. Hence the component is a double star as in Proposition 12, which applies with the induction hypothesis for the rest of $F$.

*Necessity.* This part works over every field. Suppose that $u != v$ are vertices of degree at least three in the same component of a forest, at distance $delta != 2$. Take the path between them, two more neighbours of $u$, and two more neighbours of $v$. The subgraph induced on these vertices is the tree $D_delta$ that consists of a path with $delta$ edges and two further leaves at each end. By Lemma 5 it is enough to show that $D_delta$ is not granular.

Let $delta = 1$ and let all weights be 1. The monomials correspond to the matchings of $D_1$. There are $1, 5, 4$ matchings with $0, 1, 2$ edges. The edge $u v$ is mapped to zero, since no edge is disjoint from it. A matching with two edges consists of a leaf edge at $u$ and a leaf edge at $v$. As in the case $N = 5$ of Section 4, the map from the span of the four leaf edges to the span of these four matchings has a kernel of dimension at most one, and the image of the empty matching shows that it is exactly one. So $d$ has rank $3$ there, and the homology has dimension $5 - 3 - 1 = 1$ at one edge and $4 - 3 = 1$ at two edges.

Let $delta >= 3$. There are $delta - 1$ inner vertices on the path. We give them weights in ${1, 2}$ and all other vertices weight 1. The sum of the inner weights can be any of the $delta$ consecutive numbers $delta - 1, ..., 2 (delta - 1)$, and we choose it divisible by three, say $3 k$ with $k >= 1$. Lemma 6 turns the tree into $D_(3k+1)$ with all weights 1. Lemma 7, applied $k$ times, leads to $D_1$ with all weights 1. So there is homology in two different degrees. #h(1fr) $square$

For $delta = 2$ there is only one inner vertex, and its weight, 1 or 2, is not divisible by three. This is why distance two is the exception.

= The total homology of a cycle

Let $L_0 = 2$, $L_1 = 1$ and $L_(n+1) = L_n + L_(n-1)$ be the Lucas numbers.

#stmt("Theorem 13")[Over every field, the homology of $frak(g)(C_n)$, $n >= 3$, has the total dimension
$ 2^n L_n + (2^n - 4 (-1)^n) / 3. $]

For $n = 3, ..., 8$ the values are $36, 116, 364, 1172, 3756, 12116$. They agree with the sums of the Betti numbers listed in @oeis, and the first four appear in @katsura as degeneracies of the periodic Nicolai model (see Section 8). For the path with $n$ vertices the total dimension is $2^(n-1) F_(n+2)$, with Fibonacci numbers $F_n$, by @hmp and @aldi; it also follows from the recursion in @la.

#proof[By Theorem 1 the homology of $Ext^mu (C_n)$ lies in one degree, so its dimension is $|chi (mu)|$, where $chi (mu)$ is the Euler characteristic of $Ext^mu (C_n)$. Number the vertices by $i in ZZ \/ n$. Then
$ sum_mu chi (mu) z^mu = product_i (1 - z_i) (1 - z_i z_(i+1)). $
Since $1 - z_i z_(i+1)$ is the product of the row $(1, -z_i)$ and the column $(1, z_(i+1))^T$, this is the trace of the product of the matrices $(1 - z_i) (1, z_i)^T (1, -z_i) = A_0 + A_1 z_i + A_2 z_i^2 + A_3 z_i^3$ with
$ A_0 = mat(1, 0; 0, 0), quad A_1 = mat(-1, -1; 1, 0), quad A_2 = mat(0, 1; -1, -1), quad A_3 = mat(0, 0; 0, 1). $
So $chi (mu) = tr (A_(mu_1) dots.c A_(mu_n))$ for $mu in {0, 1, 2, 3}^n$, and $chi (mu) = 0$ for all other $mu$. Note that $A_2 = A_1^2$ and $A_1^3 = 1$. We add up the numbers $|chi (mu)|$ in two parts.

_All $mu_i$ are $1$ or $2$._ Then $chi (mu) = tr (A_1^N)$ with $N = sum_i mu_i$, which is $2$ if $3$ divides $N$, and $-1$ otherwise. The first case occurs for $(2^n + 2 (-1)^n) \/ 3$ of the $2^n$ weights. The sum of the absolute values is
$ S_1 = 2^n + (2^n + 2 (-1)^n) / 3. $

_Some $mu_i$ is $0$ or $3$._ The matrices $A_0$ and $A_3$ are the projections to the two coordinates. So $chi (mu)$ is a product of entries of the matrices $A_1^s$, one entry for each, possibly empty, stretch of letters $1, 2$ between two consecutive letters $0, 3$. All these entries are $0$ or $plus.minus 1$, so we may replace them by their absolute values. Let $B_m$ be the sum of the entrywise absolute values of the matrices $A_(w_1) dots.c A_(w_m)$ over all $w in {1, 2}^m$. Of these matrices, $c_1 = (2^m - (-1)^m) \/ 3$ are equal to $A_1$, as many to $A_2$, and $c_0 = c_1 + (-1)^m$ to the unit matrix. Hence
$ B_m = mat(c_0 + c_1, 2 c_1; 2 c_1, c_0 + c_1), quad "with eigenvalues" quad c_0 + 3 c_1 = (4 dot 2^m - (-1)^m) / 3 quad "and" quad c_0 - c_1 = (-1)^m. $
Let $B(z) = sum_m B_m z^m$. We count the weights with exactly $k >= 1$ letters $0, 3$ together with a choice of one of these $k$ letters. There are $n$ positions for the chosen letter, and then the lengths of the $k$ stretches add up to $n - k$. So these weights contribute $n / k$ times the coefficient of $z^n$ in $tr ((z B(z))^k)$, and the sum over $k$ is $n$ times the coefficient of $z^n$ in $-log det (1 - z B(z))$. The eigenvalues of $B(z)$ are $(1 + 2 z) \/ ((1 - 2 z)(1 + z))$ and $1 \/ (1 + z)$, which gives
$ det (1 - z B(z)) = (1 - 2 z - 4 z^2) / ((1 - 2 z) (1 + z)^2). $
The numerator is $(1 - 2 phi z)(1 - 2 psi z)$ with $phi, psi = (1 plus.minus sqrt(5)) \/ 2$, and $phi^n + psi^n = L_n$. So the second part is
$ S_2 = 2^n L_n - 2^n - 2 (-1)^n, $
and $S_1 + S_2$ is the number in the theorem.]

= The homology of a cycle in each degree

For a complex $X$ let $P(X)$ be the polynomial in $z$ whose coefficient of $z^k$ is the dimension of the homology of $X$ in degree $k$. For $N >= 0$ we put
$ c(N) = cases(-z^(N - floor((N+1) \/ 3)) & "if" 3 "divides" N",", z^(N - floor((N+1) \/ 3)) & "otherwise.") $
Let $S_0 = 2$, $S_1 = 1 + z^2$ and $S_n = (1 + z^2) S_(n-1) + z (1 + z)^2 S_(n-2)$.

#stmt("Theorem 14")[Over every field and for every $n >= 3$,
$ sum_k dim H_k (frak(g)(C_n)) z^k = S_n (z) + sum_(k=0)^n binom(n, k) c(n + k). $]

For $n = 3$ this is $1 + 3 z + 8 z^2 + 12 z^3 + 8 z^4 + 3 z^5 + z^6$. For $n <= 8$ the coefficients are those listed in @oeis. The recursion for $S_n$ is the one that the polynomials of the paths satisfy; for paths it is in @la and, in this form, in @aldi (Lemma 5.3).

#proof[We describe the homology for every weight by a product of four matrices, and then add up. Let
$ T_0 = mat(1, 0, 0; 0, 0, 0; 1, 0, 0), quad T_1 = mat(0, 0, z; 1, 0, 0; 0, z, 0), quad T_2 = mat(0, z^2, 0; 0, 0, z; z, 0, 0), quad T_3 = mat(0, 0, 0; 0, z^2, 0; 0, z^2, 0), quad e = vec(1, 0, 1). $

_Paths._ Let $mu_1, ..., mu_m in {0, 1, 2, 3}$ be weights at the vertices of a path. We look at three complexes: $X_0$ belongs to the path with the weights $mu$; for $X_1$ the weight of the first vertex is lowered by one; for $X_2$ a new leaf of weight 1 is attached to the first vertex. We claim that
$ vec(P(X_0), P(X_1), z^(-1) P(X_2)) = T_(mu_1) dots.c T_(mu_m) e. $
For $m = 0$ we read this as $e$, since a single vertex of weight 1 has $P = z$. For the induction step let $w = mu_1$. In $X_0$, the first vertex is absent if $w = 0$. If $w = 1$, it is a leaf of weight 1 at the rest of the path. If $w = 2$, it is present together with its edge, which lowers the next weight by one and gives a shift by two. If $w = 3$, there is nothing. These are the first rows of $T_0, ..., T_3$. For $X_1$ the same holds with $w - 1$ instead of $w$, which gives the second rows. In $X_2$, the first vertex is absent if $w = 0$, and all three generators at it and at the new leaf are present if $w = 3$. For $w = 1$ and $w = 2$ we use Lemma 8 and its proof: the state that remains has degree two, and the next weight is lowered by one if $w = 1$ and unchanged if $w = 2$. This gives the third rows. If $m = 1$, there is no next vertex, and the same formulas hold.

_Cycles._ We claim that, for $mu in {0, 1, 2, 3}^n$,
$ P(Ext^mu (C_n)) = tr (T_(mu_1) dots.c T_(mu_n)) + cases(c(N) & "if all" mu_i "are" 1 "or" 2", where" N = sum_i mu_i",", 0 & "otherwise.") $
For all other $mu$ the left side is zero by Lemma 5. If all $mu_i$ are $1$ or $2$, the matrix product is $T_1^N$, since $T_2 = T_1^2$. As $T_1^3 = z^2$, its trace is $3 z^(2N \/ 3)$ if $3$ divides $N$, and $0$ otherwise. By Theorem 1, $P(Ext^mu (C_n))$ is $2 z^(2 N \/ 3)$ in the first case and $c(N)$ in the second, as claimed. In the other cases some $mu_i$ is $0$ or $3$. Since neither side changes under rotations, we may assume $i = 1$. Let $W = T_(mu_2) dots.c T_(mu_n)$. If $mu_1 = 0$, then Lemma 5 leaves the path with the weights $mu_2, ..., mu_n$, and $tr (T_0 W)$ is the first entry of $W e$. If $mu_1 = 3$, then Lemma 5 leaves the same path with the first and the last weight lowered by one, and a shift by three. Here $tr (T_3 W)$ is the second entry of $W e'$ with $e' = (0, z^2, z^2)^T$. It remains to note that $T_0 e' = 0$ and $T_w e' = z^3 T_(w-1) e$ for $w = 1, 2, 3$.

_Summation._ Let $M = T_0 + T_1 + T_2 + T_3$. The sum of $tr (T_(mu_1) dots.c T_(mu_n))$ over all $mu$ is $tr (M^n)$. The characteristic polynomial of
$ M = mat(1, z^2, z; 1, z^2, z; 1 + z, z + z^2, 0) quad "is" quad t^3 - (1 + z^2) t^2 - z (1 + z)^2 t, $
so $tr (M^n) = S_n (z)$ for $n >= 1$. Finally, there are $binom(n, k)$ weights with $k$ entries $2$ and $n - k$ entries $1$, and for these $N = n + k$.]

At $z = 1$ the recursion becomes $S_n = 2 S_(n-1) + 4 S_(n-2)$, so $S_n (1) = 2^n L_n$, and the sum becomes $(2^n - 4 (-1)^n) \/ 3$. So Theorem 14 contains Theorem 13, with a second proof.

*Ground states of the periodic Nicolai model.* Let $c_1, ..., c_(2n)$ be fermionic annihilation operators, with indices modulo $2n$. The periodic Nicolai model @nicolai on $2n$ sites has the supercharge and the Hamiltonian
$ Q = sum_(i=1)^n c_(2i-1) c_(2i)^dagger c_(2i+1), quad quad H = Q Q^dagger + Q^dagger Q. $

#stmt("Corollary 15")[Let $n >= 3$. The number of linearly independent states with energy zero and exactly $f$ fermions in the periodic Nicolai model on $2n$ sites is the coefficient of $z^f$ in Theorem 14. The total number of such states is $2^n L_n + (2^n - 4 (-1)^n) \/ 3$.]
#proof[We identify the state $c_(j_1)^dagger dots.c c_(j_f)^dagger |0⟩$ with the corresponding monomial in $Ext(C_n)$ over the complex numbers, where $c_(2i-1)^dagger$ stands for $x_i$ and $c_(2i)^dagger$ for the variable $y_i$ of the edge from $i$ to $i + 1$. Then $c_(2i-1)$ and $c_(2i+1)$ become the contractions $con_i$ and $con_(i+1)$, and $c_(2i)^dagger$ becomes the multiplication by $y_i$. So $Q = -sum_i y_i con_i con_(i+1)$, which is the differential $d$ up to the global sign. The number of fermions is the degree. Since $⟨psi, H psi⟩ = norm(Q^dagger psi)^2 + norm(Q psi)^2$, the kernel of $H$ is $ker Q inter ker Q^dagger$. This is the orthogonal complement of the image of $Q$ in $ker Q$, so it is isomorphic to the homology, in each degree.]

The numbers $36, 116, 364, 1172$ of states for $6, 8, 10, 12$ sites are listed in @katsura. The open chain with $2n - 1$ sites belongs in the same way to the path with $n$ vertices; it was solved in @la.

= Which graphs are granular?

In this section a _leg_ is a path of any length at least one that is attached to a graph at one of its ends, and the _inner_ vertices of a path are the vertices that are not its ends.

#stmt("Theorem 16")[Let $K$ have characteristic zero. A graph is granular if and only if each of its components is one of the following.
#set enum(numbering: "1.", indent: 0.6em, spacing: 0.62em)
+ A tree in which any two vertices of degree at least three are at distance two.
+ A cycle $C_m$, $m >= 3$, with at most three legs, all at the same vertex.
+ A cycle $C_m$, $m >= 4$, with one leg at each of two vertices at distance two.
+ $C_4$ with at most three legs at each of two opposite vertices.
+ $C_3$ or $C_4$ with at most one leg at each vertex.
+ $C_6$ with one leg at each of two opposite vertices, or at each of three alternate vertices.
+ $C_m$, $m >= 3$, with a triangle on one edge, that is, with one more vertex that is joined to both ends of the edge.
+ The graph in 7 with $m = 3$ and a leg at a vertex of degree three, or a leg at a vertex of degree two, or both.
+ The graph in 7 with $m = 4$ and with one leg at each vertex of one of these sets: an end of the edge $e$ that carries the triangle; an end of the opposite edge $f$ of $C_4$; both ends of $f$; two opposite vertices of $C_4$.
+ The graph in 7 with $m = 5$ and a leg at the vertex of $C_5$ opposite to the edge that carries the triangle.
+ $K_4$ with at most one leg; the fan, that is, a path with four vertices and one more vertex joined to all of them, with at most one leg, at this vertex; the graph that consists of a triangle and a triangle on each of its edges.
]

#figure(image("graphs.svg", width: 100%), caption: [The 39 reduced graphs, with the numbers of Theorem 16. The granular connected graphs with a cycle, in characteristic zero, are exactly the graphs that arise if every blue edge is replaced by a path of any length at least one.], supplement: [Figure]) <fig>

So there are a few infinite families and a few exceptional graphs, as @hmp expected. The items 2 to 11 are a description in words of the graphs in @fig. To see this, note that a blue edge lies on a leg, or on a path with three inner vertices of degree two, or on $C_4$. The rest of this section proves that the graphs in the figure are the right ones.

*Reduction.* Let $G$ be a connected graph with a cycle. An _arc_ of $G$ is a path $p_0 - p_1 - dots.c - p_(a+1)$ whose inner vertices $p_1, ..., p_a$ are different and have degree two; $p_0 = p_(a+1)$ is allowed. We call $G$ _reduced_ if no leaf is adjacent to a vertex of degree two and no arc has four inner vertices. Two operations lead to a reduced graph: if a leaf $x$ is adjacent to a vertex of degree two, remove $x$; if an arc has four inner vertices, remove one of them and join its neighbours.

#stmt("Proposition 17")[Over every field, neither operation changes whether the graph is granular.]
#proof[_Legs._ Let $z$ be a leaf of a granular graph $G$, and let $G + x$ arise by joining a new vertex $x$ to $z$. We show that $G + x$ is granular; the converse is clear from Lemma 5. Let $mu$ be a weight. If $mu_x$ is $0$ or $2$, Lemma 5 leads to $G$. If $mu_x = 1$ and $mu_z$ is $0$ or $3$, Lemma 5 at $z$ leads to $G - z$ and an isolated vertex. If $mu_x = 1$ and $mu_z$ is $1$ or $2$, Lemma 8 leads to $G - z$. All these graphs are granular.

_Arcs._ Let $u$ and $w$ be vertices of a graph $H$, where $u = w$ is allowed, and let $G_a$ be $H$ with a path with $a$ new inner vertices between $u$ and $w$. We show for $a >= 3$ that $G_a$ is granular if and only if

#h(1em) (i) #h(0.3em) $H'$ is granular, where $H'$ is $H$ with a new leaf at $u$ and another new leaf at $w$, and \
#h(1em) (ii) #h(0.3em) for $N = 3, 4, 5$ and all weights on $H$, the piece of $G_N$ with weight 1 at all $N$ new vertices is concentrated.

These conditions do not depend on $a$, which proves the claim. If $G_a$ is granular, then so is $G_a$ without its second new vertex, and this graph contains $H'$ as an induced subgraph. So (i) is necessary. Assume (i). If some new vertex has weight $0$ or $3$, Lemma 5 leads to $H$ with legs at $u$ and $w$, and possibly to other graphs of this kind with fewer vertices. They are granular by (i) and the first part. It remains to consider the weights that are $1$ or $2$ at all new vertices. Let $N$ be the sum of these $a$ weights. By Lemma 6 we can pass to $G_N$ with weight 1 at all new vertices. If $N >= 6$, we apply Lemma 7 to the second, third and fourth new vertex. Their neighbours, the first and the fifth new vertex, are different and not adjacent. This leads to $G_(N-3)$, and we continue until $N$ is $3$, $4$ or $5$. The possible sums $N$ are the numbers from $a$ to $2a$. These are at least four consecutive numbers, so $3$, $4$ and $5$ all occur at the end, and (ii) is necessary and, together with (i), sufficient.]

*Disjoint unions.* The complex $Ext(G)$ of a disjoint union is the tensor product of the complexes of the components, also for each weight. So over every field a graph is granular if and only if all its components are.

*The graphs in the figure are granular.* This is a finite computation. By Lemma 5 we need the basic weights of the 39 graphs and of their induced subgraphs without isolated vertices. These are 76 graphs with 4218 basic weights. For each of them there is a certificate, which consists of a degree $kappa$ and a list of pairs $(m_i, c_i)$, where $m_i$ is a monomial and $c_i$ is a linear combination of monomials with integer coefficients. In $d c_i$ the coefficient at $m_i$ is not zero, and the coefficients at $m_1, ..., m_(i-1)$ are zero. Moreover, each monomial of a degree other than $kappa$ is one of the $m_i$ or one of the leading terms of the $c_i$. This is Gaussian elimination written down as a list, and it shows that the homology is zero in all degrees except $kappa$.

*There are no others.* Let $G$ be a reduced connected graph with a cycle that is granular. By Lemma 5 no graph that is not granular is an induced subgraph of $G$. We use 86 such graphs with 5 to 10 vertices, which we call _forbidden_. For each of them there is a weight for which the homology is not zero in two degrees; in each of the two degrees this is shown by a cycle $z$ and a linear functional that vanishes on the image of $d$ and not on $z$.

A shortest cycle of $G$ is an induced subgraph. If it has at most 12 vertices, $G$ contains one of the graphs $C_3, ..., C_12$. Otherwise $G$ contains an induced path with 12 vertices. We suppose that $G$ is not one of the 39 graphs, and we exclude one graph after the other as an induced subgraph of $G$, in a list $H_1, ..., H_231$ that contains $C_3, ..., C_12$ and this path. Let $H$ be a graph in the list. If $H$ is not reduced, it has a leaf next to a vertex of degree two, or an arc with four inner vertices. As $G$ is reduced, one of these two or four vertices has a neighbour $x$ in $G$ outside of $H$. If $H$ is reduced, it is one of the 39 graphs. Then $G != H$, and since $G$ is connected, there is a vertex $x$ outside of $H$ with a neighbour in $H$. In both cases we go through all possible sets of neighbours of $x$ in $H$. For each of them, the graph induced on $H$ and $x$ contains a forbidden graph or a graph that is earlier in the list. The list is arranged as 231 decision trees, one for each $H$. So none of the graphs in the list is an induced subgraph of $G$, a contradiction. #h(1fr) $square$

*Independent checks.* All these computations, and the fact that the items 2 to 11 describe the graphs that arise from the 39 graphs, are verified in Lean (Section 10). The computations were also done by other programs, before the formalization. The integral homology of all pieces with basic weights was computed for the 37 graphs in the figure other than $C_3$ and $C_4$ with Smith normal forms, and the dimensions for all weights were computed modulo two primes. The completeness of the list was also checked with another finite case distinction, by induction on the number of vertices. A direct search, which does not use Proposition 17, found that there are $2, 6, 13, 25, 40, 62, 94, 137, 199$ connected granular graphs with $3, ..., 11$ vertices, counting trees. These are exactly the graphs in Theorem 16.

#stmt("Remark 18 (other characteristics)")[Proposition 17 and the last part of the proof hold over every field, since the dimension of the homology in positive characteristic is at least the one in characteristic zero. So over every field a connected granular graph with a cycle arises from one of the 39 graphs. Conversely, by the integral homology that we computed, all of them remain granular in characteristic $p >= 5$. In characteristic 3 the cycles and 17 of the 37 other graphs remain, and in characteristic 2 the cycles and 11 of them. This remark is not verified in Lean.]

= Formal verification

Theorems 1, 2, 13, 14 and 16, Proposition 17, Corollaries 3 and 15 and the fact that the stars in Remark 4 are not granular are verified in Lean 4 with Mathlib, both v4.35.0. The Lie algebra `GraphLie K G`, its exterior algebra and the differential are defined in the file `GraphLie.lean`, which does not depend on the rest of the project. It contains proofs that `GraphLie K G` is a Lie algebra, that the bracket is the one described in Section 1, and that the differential satisfies the usual formula
$ d (m_1 and dots.c and m_r) = sum_(i < j) (-1)^(i+j-1) [m_i, m_j] and m_1 and dots.c hat(m)_i dots.c hat(m)_j dots.c and m_r. $
The property `IsGranular K G` is stated in these terms, and `TotalHomology d` is the kernel of $d$ modulo its image. The space `DegreeHomology K G k` is the kernel of $d$ on the $k$-th exterior power modulo the image of the next one, and `poincare n` is the right side of Theorem 14. The main statements are:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
theorem isGranular_cycleGraph (n : ℕ) : IsGranular K (SimpleGraph.cycleGraph (n + 3))

theorem isGranular_forest_iff [CharZero K] (hG : G.IsAcyclic) : IsGranular K G ↔
    ∀ u v, u ≠ v → 3 ≤ G.degree u → 3 ≤ G.degree v → G.Reachable u v → G.dist u v = 2

theorem isGranular_tree_iff [CharZero K] (hG : G.IsTree) : IsGranular K G ↔
    (∀ u v, 3 ≤ G.degree u → 3 ≤ G.degree v → u = v) ∨
    ∃ u v, u ≠ v ∧ G.dist u v = 2 ∧ ∀ w, 3 ≤ G.degree w ↔ w = u ∨ w = v

theorem isGranular_iff_listed [CharZero K] : IsGranular K G ↔ ∀ c : G.ConnectedComponent,
    (c.toSimpleGraph.IsAcyclic ∧ ∀ u v : c, u ≠ v → 3 ≤ c.toSimpleGraph.degree u →
      3 ≤ c.toSimpleGraph.degree v → c.toSimpleGraph.dist u v = 2) ∨ Listed c.toSimpleGraph

theorem cycleGraph_total (n : ℕ) :
    3 * (finrank K (TotalHomology (GraphLie.d (K := K) (G := cycleGraph (n + 3)))) : ℤ)
      + 4 * (-1) ^ (n + 3) = 3 * 2 ^ (n + 3) * lucas (n + 3) + 2 ^ (n + 3)

theorem cycleGraph_poincare (n k : ℕ) :
    (finrank K (DegreeHomology K (cycleGraph (n + 3)) k) : ℤ) = (poincare (n + 3)).coeff k

theorem nicolai_sector (n f : ℕ) : (finrank ℂ ↥(LinearMap.ker (hamiltonian (n + 3)) ⊓ sector f) : ℤ)
    = (poincare (n + 3)).coeff f

theorem not_isGranular_star [Fintype V] {p : ℕ} [CharP K p] (r : V)
    (h : Fintype.card V = 2 * p) : ¬ IsGranular K (starGraph r)
```
]

The formal proof follows the steps above. Instead of the representation theory of $frak(s l)_2$ it splits off the strings of Section 5 one leaf at a time. In Theorem 13 the sum of the numbers $|chi (mu)|$ is computed by a recursion for sums over traces instead of generating functions. Theorem 14 is proved as in Section 8, but the dimension of the homology for a weight with an entry $0$ or $3$ is taken from the Euler characteristic. For Remark 4 it uses that the Euler characteristic of the piece is zero, so that a granular star would have no homology in this weight.

In the statement of Theorem 16, `Listed` is an inductive predicate with one constructor for each graph or family of graphs in the items 2 to 11. We show four of the fifteen constructors:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
inductive Listed (G : SimpleGraph V) : Prop
  | item2 (m a b c : ℕ) (f : G ≃g legs (cycleGraph (m + 3)) ![(0, a), (0, b), (0, c)])
  | item3 (m a b : ℕ) (f : G ≃g legs (cycleGraph (m + 4)) ![(0, a + 1), (2, b + 1)])
  | item7 (m : ℕ) (f : G ≃g cycleTri m)
  | item11b (a : ℕ) (f : G ≃g legs fan ![(none, a)])
  ...
```
]

Here `legs C L` is the graph $C$ with a leg of length $ell$ at the vertex $v$ for each entry $(v, ell)$ of the list $L$, where a leg of length $0$ is no leg, and `cycleTri m` is the cycle $C_(m+3)$ with a triangle on one edge. These definitions are in the file `Listed.lean`, which does not depend on the rest of the project either.

The proof uses another predicate, the class `Good` of the graphs that are reduced to one of the 39 graphs by the two operations of Section 9 (we omit some implicit arguments):

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
inductive Good : ∀ {V : Type v}, SimpleGraph V → Prop
  | base (q : ℕ × ℕ) (hq : q ∈ baseGraphs) (f : gph q.1 q.2 ≃g G) : Good G
  | leg (h : LegEnd G x z w) (hG : Good (del G x)) : Good G
  | arc (h : Run G p₀ p₁ p₂ p₃ p₄ p₅) (hG : Good (contract G p₄ p₃ p₅)) : Good G
```
]

`LegEnd G x z w` says that $x$ is a leaf next to the vertex $z$ of degree two, and `Run` describes an arc with four inner vertices. The list `baseGraphs` contains the 39 graphs, coded by their adjacency matrices. The theorem `listed_iff_good` says that `Listed` and `Good` are the same. For its proof the graphs in the list are described by a small graph with legs and arcs of any length. The two operations shorten one leg or arc, so that only 130 graphs with short legs and arcs have to be compared with the 39 graphs. Conversely, if an operation leads from $G$ to a graph in the list, then the removed vertex was on a leg or an arc of $G$, and $G$ is in the list as well. The picture in @fig is not part of the formalization. A program checked that it shows the graphs in `baseGraphs`.

The certificates and the decision trees were found by Python programs. Lean does not trust these programs: it checks every certificate and every decision tree in its kernel, and `native_decide` is not used.

For Corollary 15 the file `Fermions.lean`, which is also independent of the rest, defines the state space `Fock s` of fermions on $s$ sites with the orthonormal basis of the sets of occupied sites, the annihilation operators `c j` with the usual signs, their adjoints, and from these the operators $Q$ and $H$ (`supercharge m`, `hamiltonian m`) on $2 m$ sites. It contains proofs of the canonical anticommutation relations and of the fact that `sector k`, the space of the states with exactly $k$ fermions, is an eigenspace of the number operator.

#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.6pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `Granular`)],
  table.hline(stroke: 0.4pt),
  [Definitions, formula for $d$], [`GraphLie`, `GraphLie.d`, `GraphLie.d_formula`, `IsGranular`],
  [Lemma 5], [`Cx.gcx_restrict` (weight 0)],
  [Lemmas 6 and 7], [`PathRules.lean`, `Cycle.lean`],
  [Lemma 8], [`Cx.gran_leg`],
  [Theorem 1], [`isGranular_cycleGraph`, `cycleGraph_degree`, `cycleGraph_finrank`],
  [Strings, Lemmas 10 and 11], [`Cx.exact_cones`, `Cx.star_at`, `Cx.hang_at_low`, `_mid`, `_high`],
  [Proposition 12], [`Cx.gran_double`],
  [Theorem 2, sufficiency], [`Cx.gran_forest`],
  [Theorem 2, necessity, every field], [`Cx.close_of_gran`],
  [Theorem 2, Corollary 3], [`isGranular_forest_iff`, `isGranular_tree_iff`],
  [Remark 4], [`not_isGranular_star`],
  [Theorem 13], [`cycleGraph_total`, `GB.total`, `Poly.cycle_poly`, `cnt_eq`],
  [Theorem 14], [`cycleGraph_poincare`, `finrank_weight`, `sum_weights`],
  [Corollary 15], [`nicolai_sector`, `nicolai_total`],
  [Theorem 16], [`isGranular_iff_listed`, `isGranular_iff_classification`],
  [Items 2 to 11 and the 39 graphs], [`Listed`, `listed_iff_good`],
  [Proposition 17, every field], [`LegEnd.gr_iff`, `Run.gr_iff`],
  [Disjoint unions, every field], [`isGranular_iff_components`],
  [The 39 graphs are granular], [`base_gran`],
  [The 86 graphs are not granular], [`forbidden_not_gran`],
  [The search among reduced graphs], [`exists_base`],
  table.hline(stroke: 0.7pt)))

= Remarks

+ Lemma 8 is a version of Lemma 3.3 of @hmp, which attaches a leaf to a leaf.
+ The complexes of Section 4 with all weights 1 are chain complexes of matching complexes. The period three in Lemma 7 is the one known for independence complexes of paths and cycles @kozlov and for subdivisions of edges @csorba. The homology of the free two-step nilpotent Lie algebra, which belongs to the complete graph, was determined in @sigg.
+ In the language of Corollary 15, the weight $mu$ consists of $n$ conserved charges of the periodic Nicolai model, and Theorem 1 says that for fixed values of these charges all states of energy zero have the same number of fermions. For the interpretation of the complex of any two-step nilpotent Lie algebra as supersymmetric quantum mechanics see @aldiqma.
+ On 24 December 2026 we searched arXiv, Zenodo, GitHub, the web and the literature on the Nicolai model for earlier answers to the questions of @hmp and for formulas as in Theorems 13 and 14, and found none. We may have missed some.
+ The mathematics and the code were developed with AI assistance. The formula in Theorem 13 and the relation to the Nicolai model were first suggested by GPT Astra, which also asked for the refinement by degree.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
