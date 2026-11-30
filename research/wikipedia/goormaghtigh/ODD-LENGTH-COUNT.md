# Counting prime Goormaghtigh numbers

Let $R_b(d)=1+b+\cdots+b^{d-1}$. For every real $X\ge1$, at most
$$
32\exp\!\sqrt{\log 2\,\log X}
$$
distinct positive integers $N\le X$ have two representations $N=R_x(d)=R_y(e)$ with $x\ne y$, both bases at least two, and both lengths odd and at least three. The bound includes every **prime** satisfying DeepMind’s original Goormaghtigh predicate. An even length $2j\ge4$ would give the nontrivial factorization $R_b(2j)=R_b(j)(b^j+1)$. It remains open whether $31$ and $8191$ are the only values with two nontrivial representations. [Original predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Goormaghtigh.lean) · [Prime inclusion](GoormaghtighOddWitnesses.lean) · [Real-cutoff bound and literal type comparison](GoormaghtighPrimeFrequency.lean)

## Why the smaller base is bounded

Order the bases $2\le x<y$. The longer length belongs to $x$, so write the two lengths as $2k+1$ and $2l+1$ with $k>l$. Put $c_i=\binom{2i}{i}/4^i$ and $P_k(x)=\sum_{i=0}^k c_ix^{k-i}$. The convolution $\sum_{i+j=n}c_ic_j=1$ controls the square of the truncation and gives
$$
0\le\sqrt{R_x(2k+1)}-P_k(x)\le 1/x.
$$
The two approximations lie below the same square root. Their distance is at most $1/x$. [Coefficients](GoormaghtighHalfBinomial.lean) · [Convolution](GoormaghtighSquareConvolution.lean) · [Finite square bounds](GoormaghtighTruncatedSquare.lean)

The number $2^k k!P_k(x)$ is an odd integer for every integer base $x\ge2$. Since $(2^k k!)/(2^l l!)$ is even, $P_k(x)$ and $P_l(y)$ differ. Both belong to $4^{-k}\mathbb Z$, so their distance is at least $4^{-k}$. This gives $x\le4^k$. Nesterenko and Shorey’s Theorem 3 gives a sharper bound on the smaller base in terms of the common divisor of $d-1$ and $e-1$. The proof here uses square-root truncations for odd lengths and supplies its own bound. Grantham’s finite search establishes the two known primes as the only examples below $10^{700}$. [Parity](GoormaghtighOddDenominators.lean) · [Grid spacing](GoormaghtighSquareGap.lean) · [Smaller-base estimate](GoormaghtighRungeBase.lean) · [Nesterenko and Shorey](https://matwbn.icm.edu.pl/ksiazki/aa/aa8345.pdf) · [Grantham](https://math.colgate.edu/~integers/y98/y98.pdf)

## Counting distinct values

At $X\le2^{4m^2}$ the leading term gives $x^{2k}\le X$, hence $k\le2m^2$. For $k\le m$ sum the bounds $4^k$. For $m<k\le2m$ the leading term bounds $x$ by $2^{3m-k}$, so these bounds also have a geometric sum. For $k>2m$ there are at most $2^m$ candidate bases at each length. Summing yields at most $8\cdot4^m$ values. Taking $m=\lceil\sqrt{\log X/(4\log 2)}\rceil$ gives the displayed estimate. [Length ranges](GoormaghtighLengthRanges.lean) · [Finite count](GoormaghtighFiniteCollisionCount.lean)

## What fixed-length finiteness gives for all values

Davenport, Lewis and Schinzel proved finiteness when both distinct lengths are fixed. With this result as the explicit hypothesis `Goormaghtigh.FixedLengths.FixedPairBound`, Lean proves that for every $\varepsilon>0$ and all sufficiently large real $X$, at most $X^\varepsilon$ integers up to $X$ satisfy the full original predicate. There is no prime or parity restriction in this implication. At cutoff $T^m$ the bounded-length pairs contribute a constant depending on $m$. Every longer representation has base at most $T$, and eventually its length is at most $T+1$. Letting $m$ grow absorbs the resulting quadratic bound in $T$. [Fixed-length hypothesis and counting argument](GoormaghtighFixedPairCount.lean) · [Conditional all-cutoff transfer](GoormaghtighAllCutoffs.lean) · [Davenport, Lewis and Schinzel’s paper](https://archives.trin.cam.ac.uk/index.php/equations-of-the-form-f-x-g-y-with-d-j-lewis-and-a-schinzel) · [Statement for the repunit equation](https://personal.math.ubc.ca/~bennett/BeGaMa-PMD-2020.pdf#page=2)

OMA’s active reductions split the three-digit cases from larger lengths and impose conditions on the difference of the bases, their gcd and the length gap. [Base and length-gap reduction](https://github.com/lefttosolve2/open-math-agents/pull/129684) · [Original reduction](https://github.com/lefttosolve2/open-math-agents/pull/3044)

## Verification

Independent Lean 4.33.1 kernel replay rebuilt the pinned host module and twelve local modules. All 23 named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. From the notebook root set `runner="$PWD/scripts/replay-research"`, then run the following command in the pinned Lake environment.

```sh
lake env python3 "$runner" GoormaghtighPrimeFrequency GoormaghtighAllCutoffs
```
