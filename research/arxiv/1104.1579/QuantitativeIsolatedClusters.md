# Lower counts for a fixed cluster of isolated Cunningham seeds

Fix a cluster size $m$. There is an exponent $E$ depending only on $m$ with the following property. For every positive gap modulus $M$, there are an interval of offsets $[0,D]$, a fixed set $U$ of at least $m$ positive multiples of $M$ in it, and a constant $c>0$. For every finite isolation depth $H$, there are arbitrarily large $N$ for which at least

$$
\frac{cN}{(1+\log(3N))^E}
$$

distinct integers $N<x\le 2N$ have both of the following properties.

- The primes in $[x,x+D]$ are exactly the numbers $x+u$ for $u\in U$. Their consecutive gaps are thus divisible by $M$.
- Each such prime starts an exact length-one Cunningham chain of each kind. Its first $H$ positive iterates under $p\mapsto 2p+1$ and under $p\mapsto 2p-1$ are composite.

The same $U,D,c$ work at every depth. The successful intervals may depend on $H$. Before fixing the exact pattern, the corresponding count for at least $m$ isolated prime translates holds in **every sufficiently large dyadic interval** for any sufficiently large fixed admissible tuple. The previous theorem gave unbounded occurrence without a count bound. Neither result implies infinitely many prime chains of length greater than one. [Lean theorem](CunninghamQuantitativeIsolatedClusters.lean.in) · [All-interval count before fixing the pattern](CunninghamClusterIsolatedCount.lean.in) · [Earlier qualitative theorem](https://github.com/vincentkoc/solved-conjectures/pull/639) · [Pinned exact chain predicates and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Counting the translates

Let $k$ be a tuple size supplied by the previously verified variational bound for Maynard’s sieve. For a smooth test function with positive margin at distribution exponent $1/4$, the uniform asymptotic for $S_2-\rho S_1$ gives a lower bound of order $N/(1+\log(3N))^{k+1}$ in every allowed presieve residue. To remove the weights, write $G$ for the set of translates with more than $\rho$ primes in that residue. Nonnegativity of the weights and Cauchy–Schwarz give

$$
(S_2-\rho S_1)^2\le k^2 |G| \sum_{N<n\le 2N} w_n^2.
$$

[Uniform lower margin](CunninghamClusterAsymptoticMargin.lean.in) · [Count inequality](CunninghamClusterCountingMargin.lean.in)

Write $\tau_r$ for the $r$-fold divisor function. Submultiplicativity and the convolution identity $\tau_{2r}=\tau_r*\tau_r$ imply $\tau_2(n)\tau_r(n)\le\tau_{2r}(n)$ for $n>0$. Iterating bounds $\tau_2(n)^a$ by $\tau_{2^a}(n)$. The Dirichlet series for the latter at $s=1+1/\log X$ and the bound $\zeta(s)\le s/(s-1)$ then give a mean bound of $eX(1+\log X)^{2^a}$. The squared weight is bounded by the fourth power of the maximum sieve coefficient times a sum of $4k$-th divisor-count powers at individual translates. The maximum smooth coefficient costs at most a constant times $(\log N)^k$. Consequently the full weight second moment is at most a constant times $N(1+\log(3N))^{4k+2^{4k}}$. The proof uses $E=2(k+1)+4k+2^{4k}$. It makes no claim of sharpness. [Divisor moments](CunninghamClusterDivisorMoments.lean.in) · [Weight moment](CunninghamClusterWeightMoments.lean.in) · [Smooth coefficient bound](CunninghamClusterSmoothMoment.lean.in) · [Prime-rich count](CunninghamClusterPrimeRichCount.lean.in)

The presieve modulus grows with $N$. At each fixed $H$, it eventually contains all prime divisors needed to force the unwanted offsets and orbit iterates composite. The sieve constant was fixed before this finite mask. Partition the resulting translates by their exact prime offsets inside the tuple. A largest class loses at most the number of subsets of the tuple. Choosing one sufficiently large interval for each increasing depth and passing to an infinite fibre fixes one subset and one positive constant. Isolation at larger depths implies isolation at all smaller depths. [Masked count](CunninghamClusterMaskedCount.lean.in) · [Fixed pattern](CunninghamClusterFixedCount.lean.in) · [Maynard on quantitative prime clusters](https://arxiv.org/abs/1405.2593) · [Banks, Freiberg and Turnage-Butterbaugh on consecutive primes in tuples](https://arxiv.org/abs/1311.7003)

As a finite check of the endpoint predicates, an Eratosthenes sieve found 81 starts in $65{,}536<x\le131{,}072$ with exactly the prime offsets $6,12$ in $[0,12]$ and three composite iterates under each recurrence at both primes. The first starts were 65,915, 65,945 and 66,331. This calculation illustrates the predicates at one depth.

## Sources and replay

Live DeepMind issue and PR searches recovered the two canonical exact-length declarations. The source file matched its pinned blob. The OMA searches returned no matching cluster count, and the LTS Cunningham records concerned the exact-length infinitude questions. The personal notebook already contains the conditional cluster theorem, the bounded-gap result and the unconditional qualitative cluster theorem. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind) · [Conditional cluster result](https://github.com/vincentkoc/solved-conjectures/pull/461) · [Bounded gap result](https://github.com/vincentkoc/solved-conjectures/pull/632)

Use the pinned Lean 4.33.1, Mathlib, PrimeGapsLib and Bombieri–Vinogradov environment described in the earlier replay. The quantitative option uses the same external dependency closure as the qualitative theorem. The declaration is `CunninghamChain.ClusterCounts.quantitative_isolated_cluster`. [External pins and environment](UnboundedConsecutiveIsolatedClusters.md#source-checks-and-replay)

```sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --counts)
```

Lean 4.33.1 rebuilt 26 notebook modules in clean output and separately kernel-replayed each. The 11 named declarations audited in the ten new modules reported only `propext`, `Classical.choice` and `Quot.sound`. All 282 resolved Formal Conjectures sources matched the pin. The external source manifests matched the previously replayed 190 PrimeGapsLib modules and 916 Bombieri–Vinogradov modules.

Codex assisted with the formalization.
