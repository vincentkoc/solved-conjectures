# Factorial collision shortfalls in prime progressions

Fix $0<A<1/200$. For every sufficiently large $K$, choose **any** positive integer $m$. For all sufficiently large $X$ depending on $K$ and $m$, more than
\[
1-\exp(-AK/\log K)
\]
of the primes $p\le X$ with $p\equiv1\pmod m$ have at least $\lceil 0.9K/\log K\rceil$ distinct indices $j$ at which $j!\equiv(j-\ell)!\pmod p$ for a certified prime length $K<\ell\le2K$ and $1\le j-\ell<j<p$. At least as many nonzero residues are absent from $1!,\ldots,(p-1)!$. The denominator counts only primes in the chosen progression. The lower bound on $K$ is independent of $m$. [Ordinary-prime theorems](Erdos478NaturalProgressionShortfalls.lean.in) · [Exact denominator](Erdos478RelativePrimeShortfalls.lean)

For example, choose $m=((2K)!)^2$. Every prime length through $2K$ divides $\varphi(m)$, so the usual argument for a quotient of order coprime to the next gap length cannot account for this example. The same exponential estimate still holds. The cutoff $X$ is allowed to grow with this modulus. [Factorial-modulus specialization](Erdos478NaturalProgressionShortfalls.lean.in) · [Cyclotomic splitting test](Erdos478CyclotomicGapSelection.lean)

## Solvable side observations

The theorem also accepts a positive-density condition on observation primes described, outside a finite exceptional set, by the number of roots of a fixed monic separable integer polynomial whose splitting field has solvable Galois group. The polynomial, its root-count test and its positive density may all be chosen after $K$. A condition of this kind can select correlated prime observations. For $H(K)/K\to L>1$, put $c=L-1$ and choose $0<b<c$. The same conditional conclusion holds at threshold $\lceil bK/\log K\rceil$ for every $0<A<cI(b/c)$, where
\[
 I(u)=\tfrac12\{u\log u+(2-u)\log(2-u)\}.
\]
[Condition and relative stopping law](Erdos478ConditionalPolynomialTests.lean) · [Proportional bands](Erdos478ProgressionUniformBands.lean)

For any fixed finite schedule of certified prime lengths greater than two, the conditional ordinary density of crossing a predictable capital threshold $B>0$ exists and is at most $1/B$. The group theorem allows the capital weight and the subsequent strategy to depend on the value of the solvable quotient. In the ordinary-prime statement the condition is a root-count test. The arithmetic transfer uses the existing joint root-count theorem and the checked degree-one prime ideal theorem. [Weighted finite-group bound](Erdos478ConditionedGapWealth.lean) · [Joint arithmetic observations](Erdos478SolvableGateObservables.lean)

## Why the band survives conditioning

Fixing all earlier roots leaves a doubly transitive action on the roots of the next certified prime-degree gap polynomial. Given distinct roots $x,y$, choose a third root $z$. Take $u$ fixing $z$ and carrying $x$ to $y$, and $v$ carrying $z$ to $x$. The commutator $uv(vu)^{-1}$ sends $x$ to $y$. Imposing one more abelian quotient therefore leaves a transitive normal image, whose order is divisible by the prime degree. The nonaffine prime-degree theorem restores double transitivity. Induction down the derived series proves the claim for the full solvable quotient. Each permissible relative coset consequently has the two moments required by the stopped exponential estimate. [Commutator](Erdos478CommutatorPointTransport.lean) · [Derived series](Erdos478SolvableRootRefinements.lean) · [Relative Galois kernel](Erdos478SolvableGapKernels.lean) · [Müller’s prime-degree theorem](https://arxiv.org/abs/math/0310200)

The earlier notebook gives individual witnesses, quantitative abundance, and exact complete-splitting densities in progressions. It also gives the exponential band estimate over all observation primes. Here the exceptional fraction is relative to a condition chosen after the band, and the bound is independent of that condition's density. The canonical Erdős 478 limit over all primes remains open. Historical priority for this uniform conditional estimate is unestablished. [Previous progression witnesses](https://github.com/vincentkoc/solved-conjectures/pull/32) · [Abundance](https://github.com/vincentkoc/solved-conjectures/pull/44) · [Saturation patterns](https://github.com/vincentkoc/solved-conjectures/pull/196) · [All-prime stopped estimate](https://github.com/vincentkoc/solved-conjectures/pull/1022) · [Klurman and Munsch](https://doi.org/10.5802/jtnb.974) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Verification

Lean 4.33.1 independently kernel-replayed 346 modules across 521 internal import edges. The clean replay built 11 modules from source and reused 335 objects after checking source, dependency and object-part hashes. The closure includes 197 modules from the pinned analytic port. All 11 new objects matched the strict development builds byte for byte. The audit checked 58 new public declarations and 14 prerequisites. Each uses only propext, Classical.choice and Quot.sound. Twelve typed comparisons cover the upstream limit and interval, the relative prime denominator, the order of quantifiers, positive-density solvable and cyclotomic conditions, predictable crossings, the factorial modulus and the eligible prime-length density. The host declaration retains its existing placeholder axiom. The build checked 283 host sources at the original campaign pin.

From the pinned Formal Conjectures Lake environment, run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target solvable-progressions
```
