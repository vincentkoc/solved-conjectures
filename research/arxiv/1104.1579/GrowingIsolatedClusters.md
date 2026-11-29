# Growing composite stretches at consecutive Cunningham prime seeds

For each cluster size $m$ there are integers $k\ge2$ and $E$ with the following property. Given a positive gap modulus $M$, one can fix a window length $D$, a set $U\subseteq[1,D]$ of at least $m$ offsets divisible by $M$, and a constant $c>0$. For arbitrarily large integers $N$, at least
$$
\frac{cN}{(1+\log(3N))^E}
$$
starts $x\in(N,2N]$ satisfy both conditions below.

- The primes in $[x,x+D]$ are exactly the integers $x+u$ for $u\in U$. They are consecutive in the ordinary ordering of primes.
- From each of these primes, both Cunningham recurrences have composite terms at every depth from $1$ through
$$
H_k(N)=\left\lfloor\frac{\pi(\lfloor\log\log\log N\rfloor)}{2(3k+1)}\right\rfloor .
$$

Here $\pi(y)$ counts primes at most $y$. The depth tends to infinity and is determined by the interval. The pattern $U$ and constant $c$ persist along the same unbounded sequence of scales. Before the prime offsets are fixed, the prime-rich window bound holds for **all** sufficiently large $N$. The notebook's earlier count treated each fixed depth separately and allowed the threshold for $N$ to depend on that depth. [Growing cluster theorem](CunninghamGrowingSeedClusters.lean.in) · [Every sufficiently large interval](CunninghamGrowingIsolatedStarts.lean.in) · [Fixed-depth count](QuantitativeIsolatedClusters.md)

## Choosing the divisors inside the sieve modulus

Maynard's presieve uses $W$, the product of the primes at most $\lfloor\log\log\log N\rfloor$. The prime-rich count from the earlier result is uniform over all residues modulo $W$ that keep the selected offsets coprime to $W$. Use these very primes to force compositeness of the unwanted forms. Their number $z=\omega(W)$ determines how much depth the same count can support. [Uniform residue count](CunninghamClusterPrimeRichCount.lean.in) · [PrimeGapsLib and Bombieri–Vinogradov inputs](UnboundedConsecutiveIsolatedClusters.md#source-checks-and-replay)

Let $A$ be the set of $k$ admissible seed offsets in $[1,D]$. An unwanted form $ax+c$ can be made divisible by a prime $q$ without forcing any selected $x+u$ to vanish if $q$ divides neither $a$ nor any $au-c$ with $u\in A$. All these integers are nonzero. A nonzero integer of absolute value at most $2^t$ has at most $t$ distinct prime divisors, so each form excludes at most $(k+1)t$ primes. Once the prime budget exceeds this exclusion count plus the number of forms already assigned divisors, choose a fresh prime for the next form. The Chinese remainder theorem makes the assignments simultaneous. For every unassigned prime of $W$, admissibility gives a residue avoiding all selected offsets. [Prime assignment](CunninghamGrowingPrimeChoices.lean) · [Affine roots and excluded divisors](CunninghamGrowingAffineRoots.lean) · [Simultaneous residue](CunninghamGrowingPresieve.lean)

An unwanted form is either $x+i$ at an offset outside $A$, or an iterate of $2p+1$ or $2p-1$ at a selected offset. Through depth $H$ there are at most $D+1+2kH$ forms. Their slopes, intercepts and slope-offset products are at most $2^{H+D+2}$. The largest exclusion count plus the number of forms is therefore at most
$$
D+1+(k+1)(D+2)+(3k+1)H.
$$
When $z\ge2(D+1+(k+1)(D+2))$, the choice $H=\lfloor z/(2(3k+1))\rfloor$ fits. For a start $x>W$ each assigned prime is a proper divisor of the unwanted value. The dyadic prime-rich count then applies to this single residue for the chosen $N$. A finite pigeonhole argument selects an exact pattern recurring at arbitrarily large scales with the stated count. [Orbit form bounds](CunninghamGrowingOrbitForms.lean) · [Depth budget](CunninghamGrowingOrbitResidue.lean)

The primes in the pattern start exact chains of length one for both canonical predicates once $H_k(N)>0$. Infinitude for each prescribed exact length greater than one remains open. Earlier work gives a larger, logarithmic isolation radius for individual primes. It does not prescribe consecutive clusters. [Pinned Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Individual prime seeds](JointLogarithmicGaps.md) · [Banks, Freiberg and Turnage-Butterbaugh](https://arxiv.org/abs/1311.7003)

## Replay

The endpoint is `CunninghamChain.GrowingDepth.growing_isolated_cluster`. From the notebook root, use the same external packages and Lean 4.33.1 environment as the fixed-depth count. [External pins and replay environment](UnboundedConsecutiveIsolatedClusters.md#source-checks-and-replay)

```sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --growing)
```

An independent integer calculation constructed eight such residues with prime cutoffs from 1,201 to 25,013 and depths from 14 to 197. It checked 3,813 forced affine divisors and 3,606 forward iterates using the two original recurrences. In 3,235 assignments the divisor was smaller than the slope. Avoiding the prime factors of the determinants permits these assignments.

The live DeepMind statement matched the pinned blob. Searches of DeepMind issues and PRs, Open Math Agents, Left to Solve and the personal notebook located the exact-length declarations, individual logarithmic gaps and the earlier fixed-depth cluster count. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier count](https://github.com/vincentkoc/solved-conjectures/pull/646)

Lean 4.33.1 rebuilt all 31 notebook modules in a clean output directory and kernel-replayed each module separately. The 13 named axiom reports in the seven new modules used only `propext`, `Classical.choice` and `Quot.sound`. All 282 transitive Formal Conjectures sources matched the pin. The source manifests matched the previously replayed 190 PrimeGapsLib and 916 Bombieri–Vinogradov modules.

Codex assisted with the formalization.
