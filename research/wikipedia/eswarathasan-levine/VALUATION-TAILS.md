# Leading digits and the valuation of harmonic numbers

Fix a prime $p$. Write $J_p$ for the positive integers $n$ for which $p$ divides the reduced numerator of $H_n$. Set $D_p(n)=v_p(H_n)+\lfloor\log_p n\rfloor$ for $n\ge1$. For $r\ge1$, let $A_r=J_p\cap[p^{r-1},p^r)$ and $b_r=|A_r|$. The Eswarathasan–Levine conjecture asks whether $J_p$ is finite for every prime. [Pinned definition and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean)

## The ordinary and logarithmic densities

For every fixed $r$, the ordinary density of $\{n:D_p(n)\ge r\}$ exists exactly when $A_r$ is empty. It then equals zero. Consequently $J_p$ is finite if and only if **at least one positive-threshold tail has an ordinary density**. This equivalence uses the original conjecture's type and the canonical set $J_p$. Whether such a threshold exists for every prime remains open. [Natural density criterion](HarmonicValuationCriterion.lean)

Two frequencies exist for every positive threshold, including when the ordinary density fails.

| Sampling convention | Limiting frequency of $D_p(n)\ge r$ |
| --- | --- |
| Count $n<p^m$ with equal weights and divide by $p^m$, as $m\to\infty$ | $b_r/((p-1)p^{r-1})$ |
| Sum $1/n$ over $1\le n<N$ and divide by $\log N$, as $N\to\infty$ through all integers | $\displaystyle\frac{1}{\log p}\sum_{a\in A_r}\log(1+1/a)$ |

The Lean threshold is written as $r=k+1$. The first limit follows from an exact count of $b_r p^j$ on each block of numbers with $r+j$ digits. For the second, the reciprocal mass on $[ap^j,(a+1)p^j)$ tends to $\log((a+1)/a)$. Summing over allowed prefixes, taking Cesàro means over scales and bounding an arbitrary cutoff between consecutive powers gives the stated limit. [Prime-power counts](HarmonicValuationPowers.lean) · [Cylinder masses](HarmonicValuationLogCylinder.lean) · [All-cutoff logarithmic density](HarmonicValuationLogDensity.lean)

Adjacent children within a fixed prefix cannot both have positive valuation because their harmonic numbers differ by a $p$-adic unit. Thus $b_{r+1}\le\lceil p/2\rceil b_r$. The logarithmic tail probabilities tend to zero at least geometrically, with ratio bound $\lceil p/2\rceil/p<1$. [Branching bound](HarmonicValuationBranching.lean) · [Geometric tail bound](HarmonicValuationTightness.lean)

## Why the prefix decides the threshold

The remainder $H_n-p^{-1}H_{\lfloor n/p\rfloor}$ is $p$-integral. If the parent harmonic number has nonpositive valuation, the child's valuation drops by exactly one. A parent with positive valuation has an integral child. Iteration shows that, for $n$ with at least $r$ digits, $D_p(n)\ge r$ holds precisely when the first $r$ base-$p$ digits form an integer in $J_p$. [Valuation step](HarmonicValuationPrefix.lean) · [Leading-digit equivalence](HarmonicValuationBlocks.lean)

The prefix $p^{r-1}$ is always absent from $A_r$. If any allowed prefix exists, the tail fills entire intervals of one prefix and misses entire intervals of the other at arbitrarily large scales. Subtracting cumulative counts at the two endpoints of a filled interval would force any ordinary density to equal one. An empty interval forces it to equal zero. [Incompatible interval slopes](HarmonicValuationDensity.lean)

## Relation to previous work

Boyd’s tree already organizes $J_p$ by base-$p$ prefixes. Sanna’s Lemmas 3.1–3.2 use the logarithmic weight of one leading digit and identify a set with valuation $-\lfloor\log_p n\rfloor$. Wu and Chen sharpened the quantitative bounds for $J_p$ and the minimal-valuation set. Wu and Yan proved positive logarithmic density for denominator valuations in generalized harmonic sums. The statements above concern every fixed integer threshold for the ordinary harmonic numbers. [Sanna](https://iris.unito.it/bitstream/2318/1622121/1/padicharm.pdf) · [Wu and Chen](https://www.sciencedirect.com/science/article/pii/S0022314X17300252) · [Wu and Yan](https://publi.math.unideb.hu/paper/4247) · [Recent computational results and historical references](https://arxiv.org/abs/2503.15714)

The existing OMA reductions include the Boyd empty-level criterion and a finite small-prime calculation. [Empty-level reduction](https://github.com/lefttosolve2/open-math-agents/pull/25343) · [Small-prime computation](https://github.com/lefttosolve2/open-math-agents/pull/30026)

Independent replay rebuilt the pinned target and 13 proof modules. All 31 fully qualified axiom reports used a subset of the three standard axioms. All declarations are under `EswarathasanLevineConjecture.ValuationLevels`. Replay `HarmonicValuationTightness` with the [notebook runner](../../../scripts/replay-research) in the pinned Lake environment.
