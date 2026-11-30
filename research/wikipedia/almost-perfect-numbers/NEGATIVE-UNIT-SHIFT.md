# The negative unit shift of the divisor sum

For every $\varepsilon>0$ and all sufficiently large real $X$, at most $X^{1/4+\varepsilon}$ positive integers $n\le X$ satisfy both $\sigma(n)$ odd and $n\mid \sigma(n)+1$. The quotient $(\sigma(n)+1)/n$ may vary with $n$. This formalizes the fixed shift $a=-1$ in Pollack and Pomerance’s Theorem 1.1. Their published bound is uniform in a range of shifts and has an explicit subpower factor. [Pollack and Pomerance, *On the distribution of some integers related to perfect and amicable numbers*, Theorem 1.1](https://math.dartmouth.edu/~carlp/quasi-CM.pdf) · [All real cutoffs](AlmostPerfectQuarterBound.lean)

Every almost-perfect number satisfies $1+\sigma(n)=2n$, so the bound includes all almost-perfect numbers and also bounds the number of non-power-of-two witnesses in the original existence question. It remains open whether such a witness exists. The OMA reduction verifies the powers of two and splits off the power of two from the divisor sum. The notebook’s quasiperfect estimate concerns $\sigma(n)=2n+1$. [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean) · [Counts and literal type comparison](AlmostPerfectOriginalCount.lean) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116594) · [Quasiperfect result](https://github.com/vincentkoc/solved-conjectures/pull/1039)

## Proof

Write $\tau(n)$ for the number of positive divisors of $n$. If $\sigma(n)+1=kn$, then $k\le\tau(n)+1$. For a coprime factorization $n=ab$ with $b>1$, the least prime factor of $b$ is at most $2\tau(n)^2a$. Ordering the prime factors yields, at every scale $1\le y\le n$, a divisor $d$ satisfying $d\le y\le2\tau(n)^2d$. [Prime spacing](AlmostPerfectMinusOneSpacing.lean) · [Divisors at a chosen scale](AlmostPerfectDenseScales.lean)

Oddness of $\sigma(n)$ gives $n=rm^2$ with $r=1$ or $2$. Split $m=ef$ by assigning to $e$ all prime powers supported on $2d$. Then $d\mid re^2$, and $f$ satisfies $kre^2 f^2\equiv1\pmod{\sigma(re^2)}$. The modulus is odd. In each full period the number of admissible residues is at most $\tau(\sigma(re^2))$. This bound also controls the last incomplete period. [Square shape](AlmostPerfectSquareShape.lean) · [Factor split](AlmostPerfectCarrierSplit.lean) · [Residue count](AlmostPerfectCofactorClasses.lean)

Summing over $r,k,e$ bounds the count on a finite cutoff. In particular, for every integer $j\ge0$ and all sufficiently large integers $T$, the count through $T^{8(j+2)}$ is at most $17T^{2j+10}$. The ratio $(2j+10)/(8(j+2))$ decreases to $1/4$. Taking the ceiling of a suitable real root extends each fixed-scale estimate to every sufficiently large cutoff, and the positive exponent slack absorbs its constant. [Cofactor count](AlmostPerfectCofactorCount.lean) · [Cover](AlmostPerfectCanonicalCover.lean) · [Finite count](AlmostPerfectFiniteCount.lean) · [Power cutoffs](AlmostPerfectPowerCount.lean)

## Formal verification

An independent Lean 4.33.1 replay rebuilt 23 modules from source and kernel-checked each object. Two modules are the pinned upstream declarations, ten are signed notebook prerequisites and eleven implement this proof. All 35 named axiom reports, including the 19 local declarations, use only `propext`, `Classical.choice` and `Quot.sound`. In the notebook root, set `runner="$PWD/scripts/replay-research"` and run the following command in the pinned Lake checkout.

```sh
lake env python3 "$runner" AlmostPerfectOriginalCount
```
