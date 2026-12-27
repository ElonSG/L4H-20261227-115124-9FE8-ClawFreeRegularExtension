# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Regular extensions of claw free graphs with degree independent of graph order

## Original statement

    A finite undirected simple graph is claw free if it has no induced copy of the star $K_{1,3}$. Equivalently, among any three distinct neighbors of one vertex, some two are adjacent.
    
    For every integer $k\ge 0$, does there exist an integer $d\ge 0$ such that every finite claw free graph $G$ of maximum degree exactly $k$ can be extended to a finite claw free graph $H$ in which every vertex has degree $d$? The operations may add new vertices and arbitrary edges. The degree $d$ may depend only on $k$. The order of $H$ may depend on $G$.
    
    A graph $H$ is obtained from $G$ by adjoining vertices and adding arbitrary edges if there is an injection $f:V(G)\to V(H)$ such that every edge $xy$ of $G$ gives an edge $f(x)f(y)$ of $H$. Edges may also be added between old vertices.

## Source or original work

    The MathOverflow author user537146 asked this question. Louis Esperet suggested studying special graph classes. Marcin Wrochna distinguished constraints on intermediate graphs.

## Definitions and assumptions

    Only the initial and final graphs are required to be claw free. No edge or vertex may be deleted. Write $d$ for the source degree $k'$. The empty graph has maximum degree zero.
