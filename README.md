# Regular extensions of claw free graphs with degree independent of graph order

## Original statement

A finite undirected simple graph is claw free if it has no induced copy of the star $K_{1,3}$. Equivalently, among any three distinct neighbors of one vertex, some two are adjacent.

For every integer $k\ge 0$, does there exist an integer $d\ge 0$ such that every finite claw free graph $G$ of maximum degree exactly $k$ can be extended to a finite claw free graph $H$ in which every vertex has degree $d$? The operations may add new vertices and arbitrary edges. The degree $d$ may depend only on $k$. The order of $H$ may depend on $G$.

A graph $H$ is obtained from $G$ by adjoining vertices and adding arbitrary edges if there is an injection $f:V(G)\to V(H)$ such that every edge $xy$ of $G$ gives an edge $f(x)f(y)$ of $H$. Edges may also be added between old vertices.

## Source or original work

The MathOverflow author user537146 asked this question. Louis Esperet suggested studying special graph classes. Marcin Wrochna distinguished constraints on intermediate graphs.

## Definitions and assumptions

Only the initial and final graphs are required to be claw free. No edge or vertex may be deleted. Write $d$ for the source degree $k'$. The empty graph has maximum degree zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Regularization of claw-free graphs

https://api.stackexchange.com/2.3/revisions/0F49BF06-88BD-48AE-B745-067BFD6A0C0C?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2ecfddd1b735231f1fa744 / 3 / root

SHA-256: 29afe0bd12c4ca60a7d46901a5788d8885166a64cd7b507a7a432892ad4a05d6

MathOverflow 478124 by user537146, revision five, complete question from the maximum degree condition through the final independence requirement, including both permitted operations.

Let $G$ be a claw-free graph (containing no induced subgraph isomorphic to $S_4$) with $\Delta(G)) = k$ where $k$ is a constant with respect to $|V(G)|$. Is it always possible to regularize the graph with the operations:

Addition of vertices disjoint to $G$.
Arbitrary addition of edges

in such a way that if $G'$ is the resultant $k'$-regular graph, $G'$ is also claw-free and $k'$ is also independent of $|V(G)|$, $|V(G')|$?
