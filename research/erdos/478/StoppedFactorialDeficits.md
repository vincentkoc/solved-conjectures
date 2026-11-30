# Adaptive factorial gaps and an exponential deficit bound

For every $0<A<1/200$, for all sufficiently large $K$ and then all sufficiently large $X$ depending on $K$, more than $1-\exp(-AK/\log K)$ of the primes $p\le X$ omit at least $\lceil9K/(10\log K)\rceil$ nonzero classes from
\[
A_p=\{j!\bmod p:1\le j<p\}.
\]
The certificate counts distinct repeated upper endpoints with certified prime lengths in $(K,2K]$. Removing those occurrences preserves the factorial image. The earlier density-one length sieve had exceptional fraction below $101\log K/K$ at this threshold. The earlier exponential estimate used the two prime-length classes $3,4\bmod7$ and gave threshold $\lceil K/(4\log K)\rceil$. [Ordinary prime theorems](Erdos478NaturalStoppedDeficits.lean.in) · [Density-one sieve](https://github.com/vincentkoc/solved-conjectures/pull/995) · [Two-class exponential bound](https://github.com/vincentkoc/solved-conjectures/pull/330)

More generally let $H(K)/K\to L>1$ and set $c=L-1$. For $0<b<c$ let
\[
I(a)=\tfrac12\{a\log a+(2-a)\log(2-a)\}.
\]
Every $0<A<cI(b/c)$ works at threshold $\lceil bK/\log K\rceil$ for the window $(K,H(K)]$. The proof also gives the simpler range $0<A<(c-b)^2/(2c)$. The asymptotics take $K$ large first, then count ordinary primes through $X$. Erdős 478 asks for $|A_p|/p\to1-1/e$ along all primes. That limit remains open. [Band estimate](Erdos478CertifiedBandShortfalls.lean) · [Pinned host statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## A bound for all observation prefixes

Fix an increasing finite list of eligible prime lengths. At length $\ell_j$ let $R_j(p)$ count the upper indices $u$ with $1\le u-\ell_j<u<p$ and $(u-\ell_j)!\equiv u!\pmod p$. Before observing $R_j$, a rule chooses $z_j\in[0,1]$ from the entire history of earlier counts. Start with $W_0=1$ and multiply at step $j$ by
\[
\frac{2z_j^{R_j}}{1+z_j^2}.
\]
A stake of one skips the step. For every $B>0$ the ordinary prime density of $\max_{j\le T}W_j\ge B$ exists and is at most $1/B$. The same bound covers the first crossing at any point up to the finite horizon $T$. The list, rule, and horizon are fixed before the limit in the prime cutoff. [Predictable rules and stopping](Erdos478StoppedGapProducts.lean) · [Galois bound](Erdos478PredictableGapTests.lean) · [Ordinary density](Erdos478PrimePrefixCrossings.lean)

A binary rule can select or skip each length based on earlier counts. Fix $m\ge0$ and $0<a\le1$. The upper ordinary prime density is at most $e^{-mI(a)}$ for the following single event: at some prefix with $h\ge m$ selected lengths, either the number of distinct repeated upper endpoints contributed by those lengths or the total number $p-1-|A_p|$ of missing nonzero residues is at most $ah$. The theorem quantifies over all such prefixes at once for each fixed rule. Outside finitely many primes, every subset of the full list has separate endpoints for its different lengths. That cutoff works for all choices of the rule, including choices that vary with the observation prime. [Binary selection](Erdos478AdaptiveStakeProducts.lean) · [Entropy rate](Erdos478SelectedPrefixEntropy.lean) · [Simultaneous subset identity](Erdos478OrderedGapWindows.lean) · [Canonical deficit](Erdos478PrefixDeficitBounds.lean)

## Why the rule may depend on the past

A prime length $\ell$ qualifies if the rational Galois group of $(X)_\ell-1$ contains a fixed-point-free element whose $\ell$th power is nonidentity. The digit sieve gives such a witness for a relative density one of prime lengths. It includes the explicit length $41$ through the auxiliary prime $5$. The earlier binary witness also qualifies. In a common splitting field the subgroup fixing every earlier root acts transitively on ordered distinct pairs at the next eligible length. Its image contains an $\ell$-cycle because the lower root actions have orders dividing products of factorials of smaller degrees. The non-affine witness invokes the notebook’s normal-subgroup form of the prime-degree theorem. [Witness](Erdos478CertifiedGapDerangements.lean) · [Relative action](Erdos478CertifiedLowerKernel.lean) · [Prior normal-subgroup argument](Erdos478NormalPrimeRootAction.lean) · [Müller](https://arxiv.org/abs/math/0310200)

In each coset of that subgroup the new fixed-point count has first moment one and second moment two. The discrete quadratic majorant for $z^R$ therefore bounds its coset mean by $(1+z^2)/2$. The earlier counts, current wealth, and next stake are constant on each coset. Freezing the wealth on its first crossing gives the maximal inequality. The proof uses the classical nonnegative-supermartingale maximal argument and the earlier notebook’s coset moments and quadratic majorant. Choosing a constant tilt on selected steps and optimizing it gives $I(a)$. The arithmetic input is the previously checked transfer from Galois fixed-point observables to factorial endpoints at ordinary primes. [Weighted coset estimate](Erdos478CosetExponentialStake.lean) · [Earlier conditional factorial result](https://github.com/vincentkoc/solved-conjectures/pull/343) · [Time-uniform Chernoff bounds](https://arxiv.org/abs/1808.03204) · [Klurman and Munsch on factorial-gap polynomials](https://doi.org/10.5802/jtnb.974)

The inspected DeepMind and Open Math Agents entries address the canonical limit or its complement-count reduction. The earlier personal results cited above cover restricted residue classes, a fixed terminal bound, and the full density-one sieve. The specific contribution here combines the full family with adaptive stopping, distinct endpoint certificates, and the optimized proportional-band rate. Historical priority beyond the inspected sources is unestablished. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/p/Erdos478.erdos_478) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement proof](https://github.com/lefttosolve2/open-math-agents/pull/90980)

Lean 4.33.1 independently kernel-replayed 335 modules across 503 internal import edges. The clean replay built 15 modules from source and reused 320 objects after checking source, dependency and object-part hashes. The closure includes 197 modules from the pinned analytic port. All 12 new objects matched the strict development builds byte for byte. The axiom audit checked 86 new public declarations and 15 prerequisites. Six new declarations are axiom-free. The others use only propext, Classical.choice and Quot.sound. Fourteen typed fixtures check the canonical interval and prime filter, the digit witness at 41, predictability, all-prefix stopping, ordinary density, the physical deficit, entropy, and the dyadic constants. The host declaration retains its existing placeholder axiom. The build checked 283 host sources at the original campaign pin.

From the pinned Formal Conjectures Lake environment, set `notebook` to the checkout and run

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target stopped-gap-deficits
```