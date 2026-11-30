# Quantitative p-adic Littlewood approximation for quadratic numbers

For every prime $p$ and every real root $\alpha$ of an integer polynomial $ax^2+bx+c$ with $a\ne0$, there is a finite $C\ge0$ such that arbitrarily large positive integers $n$ satisfy

$$
(\log n)n|n|_p\,\|n\alpha\|\le C.
$$

Consequently the liminf in `LittlewoodConjecture.padic_littlewood_conjecture` is zero for every such root. This formalizes the prime case of the classical quadratic result of Bernard de Mathan and Olivier Teulié. Their theorem also allows bounded pseudo-absolute sequences. The unrestricted DeepMind declaration quantifies over every real number. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LittlewoodConjecture.lean) · [de Mathan and Teulié](https://doi.org/10.1007/s00605-003-0199-y) · [de Mathan’s subsequent analysis](https://doi.org/10.5802/jtnb.487)

## Pell denominators

Write $\alpha=(A+B\sqrt d)/c$, with positive denominator and positive nonsquare $d$. A positive Pell solution for $dp^2$ yields a norm-one unit $u=x+y\sqrt d>1$ with $p\mid y$. For $u^{p^k}=x_k+y_k\sqrt d$, expanding the second coordinate modulo the square of the preceding second coordinate proves $p^{k+1}\mid y_k$, including when $p=2$. Take $n_k=cy_k$.

The norm identity gives $x_k-y_k\sqrt d=u^{-p^k}$. Using the integer $Ay_k+Bx_k$ in the nearest-integer bound yields $n_k\|n_k\alpha\|\le c|B|$. The same denominators satisfy $|n_k|_p\le p^{-k}$, $k<n_k$ and $\log n_k\le\log c+p^k\log u$. One may therefore take $C=c|B|(\log c+\log u)$. Completing the square recovers both real branches for either sign of the leading coefficient. For square discriminants, multiples of the rational root’s denominator give zero error.

## Lean declarations and replay

The two public conclusions are `LittlewoodConjecture.QuadraticPell.quadratic_approximants` and `LittlewoodConjecture.QuadraticPell.original_quadratic`. The final module checks the type of the unrestricted source declaration directly. Both conclusions use the source’s `padicNorm` and `distToNearestInt`. Separate orbit estimates for the individual factors are in `LittlewoodPellArchimedean` and `LittlewoodPellOrbitBounds`.

An independent Lean 4.33.1 build compiled and kernel-replayed the canonical file and all six notebook modules at Formal Conjectures revision `f606af160664c5a10952e9a957b100a1cd45bbeb`. The 16 fully qualified axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Run the following from the notebook root, with `FC` set to the pinned project.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" LittlewoodQuadraticMixedBound)
```

The existing Open Math Agents reduction separates the well-approximable and badly approximable cases. Its merged first step treats vanishing ordinary approximation constant. The second case has a proposed valuation reformulation. The Pell construction supplies a quantitative approximation theorem on the quadratic subclass. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/8676) · [First step](https://github.com/lefttosolve2/open-math-agents/pull/9845) · [Valuation reformulation](https://github.com/lefttosolve2/open-math-agents/pull/135167)
