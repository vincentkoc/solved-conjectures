# Prime Cunningham seeds with a three-factor successor

For both Cunningham signs there is a common constant $c>0$ with the following property. For every sufficiently large natural $X$, at least $cX/(\log X)^2$ primes $p\le X$ have a successor $2p\pm1$ with at most three prime factors counted with multiplicity. Each factor $q$ satisfies $X\le(64q)^8$, and the third generated term $4p\pm3$ is composite and divisible by 5. In particular the least successor factor can exceed any prescribed bound along infinitely many prime seeds of each kind. [Count and infinitude](CunninghamPrimeThreeFactorStops.lean.in) · [Canonical term interpretation](CunninghamThreeFactorInterpretation.lean.in)

The four-factor result gives the larger roughness exponent $5/24$. Here the exponent is $1/8$ and the multiplicity bound drops to three. Primality of the successor remains the missing condition for an exact length-two chain. The minus-sign seed 2 has prime third term 5 and is excluded by the growing roughness condition. Pintz records the stronger unrestricted plus-sign approximation of a prime or semiprime second term. The present theorem also fixes a terminal divisor and gives a count for both signs at every sufficiently large cutoff. [Four-factor theorem](FourFactorSuccessors.md) · [Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Pintz, §11](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf)

## Three divisor bands

Set $x=h^{48}$. Give a prime seed its weight $\log p$, restrict it to 3 modulo 5 for the plus sign or 2 modulo 5 for the minus sign, and remove successors with a factor below $h^6$. For a surviving successor charge 5, 4 and 2 units per prime factor in the bands $[h^6,h^8)$, $[h^8,h^{12})$ and $[h^{12},h^{16})$, respectively. Four factors with total charge below 8 have product at least $h^{50}>2x+1$. Distinct-divisor sieve sums miss the multiplicities of repeated prime factors. In a band $[h^a,h^b)$, the number of seeds with $q^2\mid 2p\pm1$ for some marked $q$ is bounded by $h^b((2x+1)/h^{2a}+1)\le4h^{44}$ in the integer-rounded bound used by the proof. [Multiplicity bound](CunninghamThreeFactorWeights.lean) · [Square-divisibility error](CunninghamThreeFactorErrorScales.lean.in) · [Weighted cover](CunninghamThreeFactorSieveCover.lean.in)

Use the lower Rosser sieve at level $h^{23}$ and the three upper sieves at levels $h^{15},h^{11},h^7$. In the marked sieve the modulus is $5qd$, and $q$ is the only prime factor of $qd$ at least $h^6$. Thus the sum over distinct pairs is bounded by one sum of distribution errors through $5h^{23}$. This range is eventually below $\sqrt x/(\log x)^A$ for each fixed $A$. The Bombieri–Vinogradov theorem saves two logarithms in the weighted count. [Marked sieve](CunninghamMarkedSuccessorSieve.lean.in) · [Aggregated errors](CunninghamMarkedBandBounds.lean.in) · [Power-scale count](CunninghamThreeFactorScaleCount.lean.in)

After removing the common factor $2e^\gamma$, the lower coefficient is $\log(17/6)/(23/6)$. The costs of the three bands are bounded, up to a vanishing error, by
\[
  \frac58\frac{\log(8/6)}{15/6}
  +\frac12\frac{\log(12/8)}{11/6}
  +\frac14\frac{\log(16/12)}{7/6}.
\]
The lower coefficient exceeds their sum by approximately $0.02753555$. Lean proves strict positivity using $(4/3)^7<(17/6)^2$ and $(3/2)^5<(17/6)^2$. Multiplication by the positive sieve product and removal of the seed weights give the required count. Bracketing $X$ between $h^{48}$ and $(h+1)^{48}$ gives the stated factor 64. These bands implement a discrete version of the classical weighted-sieve subtraction. [Exact margin](CunninghamThreeBandMargin.lean) · [Coefficient comparison](CunninghamThreeBandMainMargin.lean.in) · [Kao, equation (9)](https://doi.org/10.1016/j.jnt.2017.08.011)

## Replay

Set CHEN_FORMAL to the formal subdirectory of the pinned ChenTheorem checkout. The driver verifies the source manifest, builds the compatible external modules and independently replays each through the kernel. The argument selects the three-factor count. [Pinned external source](https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal) · [Replay driver](replay-four-factor-stops)

~~~sh
export CHEN_FORMAL
runner="$PWD/research/arxiv/1104.1579/replay-four-factor-stops"
(cd "$FC" && lake env python3 "$runner" CunninghamPrimeThreeFactorStops)
~~~

At $X=10^6$, independent factorization with the stronger pilot condition $X\le q^8$ gave 9,318 plus-sign seeds and 9,249 minus-sign seeds in the prescribed classes. Of these, 2,323 and 2,276 respectively had exactly three successor factors. All 35 multisets of four divisor bands, including the band above $h^{16}$, also gave the asserted minimum exponent of 50 whenever the penalty was below 8.

Lean 4.33.1 rebuilt 28 proof modules and a separate audit module. All 29 passed independent kernel replay. All 127 axiom reports, including 73 named declarations, used only `propext`, `Classical.choice` and `Quot.sound` or a subset. All 282 recursively resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. For all 360 external modules, the raw source manifest, compatibility edits, transitive build digests and object hashes matched the independent kernel receipts.

The live Jones file matched its pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Left to Solve listed three related Cunningham reductions. Searches of DeepMind and Open Math Agents located the original declarations, reductions and termination results. The nearby weighted-sieve result in the personal notebook gives four successor factors. The present theorem reduces this to three while retaining the terminal divisor, both signs and a lower count. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind) · [Four-factor count](https://github.com/vincentkoc/solved-conjectures/pull/831)

Codex assisted with the formalization.