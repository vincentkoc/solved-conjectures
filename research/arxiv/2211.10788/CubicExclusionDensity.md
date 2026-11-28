# One ninth of primes pass the Hosoya cubic exclusion test

For a prime $p$, let $E(p)$ mean that $x^3-3x+3=0$ has a solution modulo $p$ and $11y^3-33y-27=0$ has none. Among the primes $p\le X$, the fraction satisfying $E(p)$ tends to $1/9$. Every such prime divides no term of either Hosoya diagonal. In particular, for every $c<1/9$, the fraction of primes through $X$ absent from both diagonals eventually exceeds $c$. The theorem gives the exact density of the polynomial test and a lower bound for the full set of missing primes. [Ordinary density and lower bound](HosoyaCubicNaturalDensity.lean.in) · [Divisor implication](HosoyaDicksonDivisorTests.lean)

An earlier quadratic test excludes five of the 20 reduced residue classes modulo 44. The cubic test also catches primes outside those classes, including 47 and 353. Its density alone gives no value for the intersection of the two tests. [Quadratic exclusion](ExcludedPrimeDivisors.md) · [Cubic certificates](DicksonPrimeSupport.md)

The upper diagonal is the upstream sequence $U_n=2F_n+F_{n+2}$. The lower diagonal at index $n+2$ is $2F_{n+2}+F_n$, for $n\ge0$. The DeepMind declaration asks whether infinitely many distinct primes occur as values of $U_n$. This remains open. Moree and Stevenhagen computed the density of the full prime-divisor set under GRH for the recurrence starting with $3,1$; its tail starts with $1,4$ and agrees with $U_n$. The finite polynomial test here requires no GRH. [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253)

## Why the density is one ninth

Let $A=X^3-3X+3$ and $B=X^3-363X-3267$. The identity $B(11y)=121(11y^3-33y-27)$ gives the root-count test for primes other than 11. The prime 11 passes the original test and stays in the count. Direct computation gives 1,055 successes among the 9,592 primes through 100,000. The first five are 11, 47, 107, 113 and 139.

The product $AB$ has splitting field of degree 18 over the rationals. The earlier count found two automorphisms fixing **all** roots of $A$ and moving every root of $B$. The root-count test only requires **one** fixed root of $A$. To identify the events, write $\Delta_A,\Delta_B$ for the alternating products of the three root differences. Both are nonzero and $\Delta_B^2=847^2\Delta_A^2$. An automorphism fixing no root of $B$ acts there by a 3-cycle. It fixes $\Delta_B$ and hence fixes $\Delta_A$. Its permutation on $A$ is even, so fixing one root forces it to fix all three. Exactly two of the 18 automorphisms therefore satisfy the test. [Splitting-field calculation](CubicSplittingFields.md) · [Action on the two root sets](HosoyaCubicRootAction.lean)

The notebook's joint root-count theorem identifies the mean of the test over primes with its mean over the rational automorphism group. For a pair of counts $(a,b)$ the observable is 1 when $a>0$ and $b=0$, and zero otherwise. Finite changes leave each prime mean unchanged. The Mertens specialization gives $\sum_{p\le X,\,E(p)}(\log p)/p \sim (\log X)/9$. The degree-one prime ideal theorem gives the ordinary fraction with denominator $\pi(X)$. Finally the divisor implication includes the tested primes in the set missing from both diagonals, giving the eventual lower bound. [Two prime averages](HosoyaCubicExclusionDensity.lean) · [Joint root-count theorem](../../erdos/478/Erdos478GaloisObservables.lean) · [Prime ideal theorem adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

## Scope and replay

The declarations are in `Arxiv.«2211.10788».CubicDensity`. The core proves `fixed_event_card`, `logarithmic_mean` and the ordinary statements with an explicit prime ideal theorem hypothesis. The separate `natural_density` and `eventually_missing` specialize the ordinary statements using the checked Tau Ceti port. The pinned sources use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The 197 external modules have closure digest `0fe69072de0e3e61a7eea4f6b1227303ad902bf5d6931b55c67f7c663fc99fbd`. [Pinned port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Analytic replay and provenance](../../erdos/478/FactorialDeficitDensity.md) · [Focused notebook replay](../../README.md#replay)

A clean build and independent kernel replay covered all 40 notebook modules in the core. The two ordinary-density declarations also passed an independent kernel replay after compiling the pinned 197-module external source closure. All 13 axiom reports for the new exported theorems use only `propext`, `Classical.choice` and `Quot.sound`.

For the core use the focused replay with `HosoyaCubicExclusionDensity`. For the ordinary theorem, take a snapshot from the notebook root. Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the pinned port's `lean` directory. The two external targets below supply the port objects.

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaCubicNaturalDensity.lean"; do
  cp "$input.in" "$input"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaCubicNaturalDensity
' sh "$PORT_LEAN" "$snapshot")
```

Searches of the DeepMind and Open Math Agents issues and PRs and 13,712 Left to Solve solved records found no matching formalization. Codex assisted with the Lean proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA search](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya+density) · [LTS solved records](https://lefttosolve.com/api/solved?source=deepmind)
