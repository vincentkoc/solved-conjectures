# Many Sierpiński decompositions with the least first denominator

For each prime $p>5$, put $x=\lfloor p/5\rfloor+1$. Let $N(p)$ count the pairs of positive integers $y\le z$ satisfying
$$
\frac5p=\frac1x+\frac1y+\frac1z.
$$
Every such triple has $x<y\le z$. Positivity forces the first denominator of any decomposition to be at least $x$. For every $0\le c<\log 3$ there is $C_c>0$ such that, for all sufficiently large $X$,
$$
\#\{p\le X:p\text{ prime},\ N(p)<(\log p)^c\}
\le 3+C_c\frac{\pi(X)}{\log\log X}.
$$
Thus a proportion tending to one **among primes** has at least $(\log p)^c$ ordered completions at the least first denominator permitted by positivity. The three small primes are included in the Lean exception count. Sierpiński’s question for every integer denominator remains open. [Ordinary prime bound and density](SierpinskiOrdinaryPrimeFrequency.lean.in) · [Threshold and prime exception count](SierpinskiLeastDenominatorFrequency.lean) · [Pinned predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SierpinskiEgyptianFractionConjecture.lean)

## Exact count for every prime above five

Write $t=5x-p\in\{1,2,3,4\}$, $A=px$, $D=\tau(A^2)$ and
$$
B_t=\prod_{q\mid A,\ q\text{ prime},\ q\equiv1\bmod t}(2v_q(A)+1).
$$

| $t$ | $N(p)$ |
| --- | --- |
| $1$ or $2$ | $(D+1)/2$ |
| $3$ | $(D+B_3)/4$ |
| $4$ | $(D-B_4)/4$ |

Subtracting $1/x$ leaves $t/A$. Each pair gives $(ty-A)(tz-A)=A^2$. Its smaller factor $d$ runs once through the divisors $d\le A$ with $d\equiv-A\bmod t$. Coprimality gives the congruence automatically for the complementary divisor. For $t=3,4$, the two unit residues are distinguished by a quadratic character. Summation over the prime-power factors of $A^2$ gives $B_t$. Huang and Vaughan study this square-divisor character formula and the normal order of the binary representation count as the denominator ranges over ordinary integers. Here the binary denominator is $p(\lfloor p/5\rfloor+1)$ and the sampled inputs are primes. [Divisor bijection](SierpinskiOrderedDivisorCount.lean) · [Character product](SierpinskiSquareCharacterProduct.lean) · [Four exact cases](SierpinskiPrimeGreedyCount.lean) · [Huang–Vaughan, *Mean value theorems for binary Egyptian fractions II*](https://www.impan.pl/shop/en/publication/transaction/download/product/83790)

For $t=4$ the count vanishes exactly when every prime factor of $A$ is $1\bmod4$. The example $p=61$, $x=13$ has no completion there, while $(14,95,81130)$ gives the required decomposition. A prime factor $3\bmod4$ forces $3B_4\le D$. In that case, and always for $t\le3$, $6N(p)\ge D\ge3^{\omega(A)}$. [Prime-factor lower bound](SierpinskiCharacterLoss.lean) · [Ordering, example and original declaration](SierpinskiGreedyOriginal.lean)

## Prime exceptions

For each $t\in\{1,2,3,4\}$, count the primes $8<q\le X^{1/8}$ dividing $p+t$. For the actual $t=5x-p$, these divide $x$. The sum of $1/(q-1)$ over this range is at least $\log\log X-O(1)$. A second sample uses $q\equiv3\bmod4$ dividing $p+4$, with reciprocal mass at least $(\log\log X)/4$ eventually. The finite second-moment estimate uses prime-class discrepancies at moduli through $X^{1/4}$. Bombieri–Vinogradov bounds their sum by $\pi(X)$ for large $X$. A variance bound for the four shifts and one for the residue-three sample give the stated loss. [Finite variance bound](SierpinskiPrimeShiftVariance.lean) · [Residue-three supply](SierpinskiNegativeSampleMass.lean) · [Exception estimate](SierpinskiPrimeExceptions.lean)

Webb and Vaughan’s work concerns the scarcity of denominators with no decomposition. Elsholtz and Planitzer prove lower bounds for unrestricted first denominators, including infinitely many highly represented primes in every reduced class. The existing OMA reductions construct triples using congruence and divisor conditions and include a finite verification through $10^{15}$. [Elsholtz–Planitzer](https://arxiv.org/abs/1805.02945) · [Divisor reduction](https://github.com/lefttosolve2/open-math-agents/pull/5503) · [Finite verification](https://github.com/lefttosolve2/open-math-agents/pull/52777) · [Density-zero proof](https://github.com/lefttosolve2/open-math-agents/pull/1860)

## Verification

The fourteen notebook modules use the pinned Formal Conjectures environment. The results `below_bound` and `below_density` take the explicit prime-counting Bombieri–Vinogradov hypothesis. The supplemental source discharges it with `BombieriVinogradov.bombieriVinogradov` at the pinned external revision. Its exports `ordinary_bound` and `ordinary_density` are unconditional. The comparison also reports the external theorem’s axioms. [External proof at its audited revision](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Independent external replay](https://github.com/vincentkoc/solved-conjectures/pull/502)

With `runner` the absolute path to this notebook’s `scripts/replay-research`, run in the pinned Lake environment.

```sh
lake env python3 "$runner" SierpinskiLeastDenominatorFrequency
```

The independent replay rebuilt the four DeepMind modules, fifteen signed notebook dependencies, the fourteen local proof modules, the external `Solution` entry point and the supplemental bridge. Its 77 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The external entry point used its previously kernel-replayed 916-module dependency closure. To reproduce the supplemental comparison, mount those external objects and the rebuilt notebook objects together on `LEAN_PATH`, copy `SierpinskiOrdinaryPrimeFrequency.lean.in` to `SierpinskiOrdinaryPrimeFrequency.lean` in a scratch directory, and run `lean -o SierpinskiOrdinaryPrimeFrequency.olean SierpinskiOrdinaryPrimeFrequency.lean` there in the same Lake toolchain.
