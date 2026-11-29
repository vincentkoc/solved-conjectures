# Arbitrarily many consecutive isolated Cunningham seeds

Fix a cluster size $m$ and a positive integer $M$. There is a bounded interval of offsets $[0,D]$ and a single set $U$ of at least $m$ multiples of $M$ in it. For every finite depth $H$, arbitrarily large translates of that interval contain primes **exactly** at the offsets in $U$. Each of those primes starts an exact length-one chain of both Cunningham kinds, and its next $H$ iterates under each sign are composite. Both $D$ and $U$ are fixed before $H$. The four consecutive primes 356333, 356351, 356387 and 356399 give a finite example with gaps divisible by six and six composite successors on each of the eight orbits. [Lean declarations](CunninghamUnboundedIsolatedClusters.lean.in)

The proof removes the affine-cluster hypothesis from the notebook’s `recurring_isolated_tuple` and `consecutive_cluster` conclusions. In fact, for each $m$, every sufficiently large admissible finite set of positive translates contains such a recurrent subset, with every intervening prime accounted for. For pairs the separate bound $600M$ on the gap is sharper. For general $m$ the theorem gives existence of a diameter. Jones’s infinitude conjectures for prescribed exact lengths $k\ge2$, and the number of prime returns on a single orbit, remain open here. The pinned predicates require nonprimality at the next iterate, which the proof supplies even at $H=0$. [Earlier conditional theorem](https://github.com/vincentkoc/solved-conjectures/pull/461) · [Pair bound](https://github.com/vincentkoc/solved-conjectures/pull/632) · [Pinned predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579)

## A first-moment estimate for Maynard’s quotient

Write $I(F)$ for the squared norm on the ordinary simplex, $J_i(F)$ for the squared integral in coordinate $i$ integrated over the other coordinates, and $M_k$ for the supremum of $\sum_i J_i(F)/I(F)$. We need $M_k$ to exceed any prescribed threshold for some $k$. Maynard proved a stronger asymptotic lower bound. The argument here targets just the unboundedness needed by the sieve, using PrimeGapsLib’s actual $L^2$ functionals and its verified iterated-integral formulas. [Maynard, *Small gaps between primes*](https://arxiv.org/abs/1311.4600) · [Functionals](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Analysis/IntegralOperators.lean) · [Tensor comparison](CunninghamClusterTensor.lean.in)

For a nonnegative weight $g$ supported on $[0,1/2]$, write $a=\int g$, $b=\int g^2>0$ and $c=\int u g(u)^2\,du$. Use the product weight $F(x)=\prod_{i=1}^{n+1}g(x_i)$ on the simplex. Then $I(F)\le b^{n+1}$. For a marginal, if the other $n$ coordinates sum to at most $1/2$, the entire support of the missing coordinate fits. On the nonnegative orthant the indicator of this half-simplex is at least $1-2\sum x_i$. Integrating against the squared product gives

$$
J_i(F)\ \ge\ a^2\bigl(b^n-2nc\,b^{n-1}\bigr).
$$

When $4nc\le b$, each marginal retains at least $a^2 b^n/2$. Thus $2Rb<(n+1)a^2$ suffices for $M_{n+1}>R$. [Product mass and moment](CunninghamClusterProductMass.lean) · [Marginal estimate](CunninghamClusterMarginals.lean.in) · [Quotient test](CunninghamClusterVariationalTest.lean.in)

Take $L=16R+4$ for $R\ge0$, $P=2(e^L-1)$ and $g(u)=1/(1+Pu)$ on $[0,1/2]$. The three integrals are $a=L/P$, $b=(1-e^{-L})/P$ and $c=(L-1+e^{-L})/P^2$. In particular $1/(2P)\le b\le1/P$ and $c\le L/P^2$. Setting $n=\lfloor P/(8L)\rfloor$ gives both required inequalities. The proof uses the three one-variable integral identities already present in PrimeGapsLib. [Weight](CunninghamClusterRationalWeight.lean.in) · [Unboundedness](CunninghamClusterUnboundedM.lean.in) · [Upstream integrals](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Variational/M016Asymp/MuClosedForm.lean)

## From many prime translates to consecutive seeds

Choose $k$ with $M_k>8(m+1)$. At distribution exponent $1/4$, the ordinary Bombieri–Vinogradov theorem supplies the level of distribution required by the positive sieve-sum theorem. Apply it in the prescribed class of the squarefree presieve modulus from the pair argument. This gives at least $m$ prime translates while retaining every congruence modulo prime divisors of the masking modulus. The mask forces each unwanted translate and each required successor to be composite. A finite pigeonhole argument fixes one subset of prime offsets across unbounded depths and seed sizes. Admissible positive offsets divisible by $M$ give the stated consecutive clusters. [Sieve application](CunninghamClusterManyPrimes.lean.in) · [Presieve](CunninghamMaynardPresieve.lean.in) · [Mask](CunninghamSeedOrbitMask.lean) · [Extraction](CunninghamRecurringSeedClusters.lean)

## Source checks and replay

The live DeepMind statement matched the pin. The notebook’s conditional arbitrary-size result and unconditional pair result were the closest matches in the issue and PR searches. Left to Solve’s three Jones reductions and its two OEIS records about length-four and length-five chains concern different conclusions. The Open Math Agents search returned an Erdős 1052 subproblem. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Left to Solve records](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents result](https://github.com/lefttosolve2/open-math-agents/issues/51137)

Use the Lean 4.33.1, Mathlib, PrimeGapsLib and Bombieri–Vinogradov pins and exports in the pair replay instructions. The cluster option adds three unmodified PrimeGapsLib modules for the truncated rational weight. The source digest covers all 190 sieve modules and the certificate data. Both compatibility substitutions from the pair replay are checked by reflexivity. [Build inputs](BoundedConsecutiveIsolatedGap.md#sources-and-replay) · [Replay script](replay-maynard-isolated-gap)

```sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --clusters)
```

Lean 4.33.1 rebuilt all 16 notebook modules in a clean output directory, then independently kernel-replayed each. All 11 named audits in the eight new modules reported only `propext`, `Classical.choice` and `Quot.sound`. The 282 transitive Formal Conjectures sources matched the pin. The three additional PrimeGapsLib modules were independently rebuilt and kernel-replayed alongside the previously replayed 187-module sieve closure. All 916 sources of the reused Bombieri–Vinogradov build matched its manifest.

Codex assisted with the formalization.
