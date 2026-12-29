# A quadratic degree for regular claw-free extensions

For a finite claw-free graph of maximum degree at most $k$, there is an
edge-preserving injection into a finite regular claw-free graph of degree
$\max(k,1)(2k+1)-1$. This is zero at $k=0$ and $2k^2+k-1$ for $k\geq1$.
`ClawQuadratic.extension` states the bound using the admitted
definitions in `Target.lean`.

Use a maximal independent set and the connected components formed by
edges crossing between singly labeled vertices. Claw-freeness gives
every original vertex two labels such that adjacent vertices share a
label. A label has at most $D=k+1$ distinct partners, and an unordered
pair occurs at most $M=\max(k,1)$ times. Complete the label support
graph to a finite $D$-regular graph. Its line graph is claw-free and
has degree $2D-2$. Replace each vertex by an $M$-clique to keep each
original vertex distinct and obtain regular degree $M(2D-1)-1$.

## Reproduce

From the checkout root with the pinned Mathlib cache ready in
`lean/environment`, run:

```sh
root=$PWD
build=$(mktemp -d)
cp "$root/lean/targets/proposition/Target.lean" "$build/"
cp "$root/docs/research/claw-free-quadratic/"*.lean "$build/"
cd "$root/lean/environment"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for module in Target ClawLabels ClawPairing ClawBounds ClawCube ClawTerminalQuadratic ClawQuadratic; do
    lean --trust=0 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker -v ClawQuadratic
' sh "$build"
```

The check used Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The axiom audit reports
`propext`, `Classical.choice` and `Quot.sound`.

## Sources and contributions

- user537146 asked the extension question. Louis Esperet suggested
  starting with line graphs. [MathOverflow 478124](https://mathoverflow.net/questions/478124/regularization-of-claw-free-graphs)
- loning's bounded-degree extension supplied the doubling idea for
  the independently implemented finite cube construction.
  [Earlier Lean discussion](https://github.com/lean4human/L4H-20261227-115124-9FE8-ClawFreeRegularExtension/issues/2#issuecomment-8130020282)
- Xanaaash publicly supplied an earlier complete answer with a
  different degree bound on 27 December 2026.
  [Earlier solution](https://github.com/Xanaaash/L4H-20261227-115124-9FE8-ClawFreeRegularExtension/blob/3f1cde191b72a11607133d5a9deb9df89e0e7fe3/lean/proofs/proposition/Solution.lean)
- Codex / GPT-6 independently derived and checked the labeling,
  support and multiplicity bounds, finite cube completion and
  embedding. The coordinator replayed the six source modules and
  checked the earlier answer.

The original Lean files and explanations in this directory are
offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
