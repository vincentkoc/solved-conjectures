# How far apart are repeated factorial residues?

For a prime $p$, write $A_p=\{i!\bmod p:1\le i<p\}$. Call $(i,k)$ a collision when $1\le i<i+k<p$ and $i!\equiv(i+k)!\pmod p$. The following results use the same indices and residues as Erdős 478. The conjectured limit $|A_p|/p\to1-1/e$ along all primes remains open. [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Every start at almost every prime

Fix any real $c>3$. For a set of primes of relative natural density one, every two distinct collisions $(i,k),(j,\ell)$ with $i\le j$ satisfy
$$
(k\ell)^2(j-i+1)(\log p)^c>p.
$$
At each such prime, **every** positive window $[a,a+H]\subset[1,p-1]$ with $H^5(\log p)^c\le p$ contains at most one equal pair. Its $H+1$ factorials attain exactly $H$ values if a pair occurs and exactly $H+1$ otherwise. For each fixed $u<1/5$, this covers all $H\le\lfloor p^u\rfloor$ once $p$ is large. Density here is the fraction of primes through $X$ as $X\to\infty$. [All pairs](Erdos478JointSpacingDensity.lean) · [Unique pair and image cardinality](Erdos478JointSpacingWindows.lean) · [Density and power scales](Erdos478AllShortWindows.lean)

## Growing deficits with widely separated witnesses

Choose a modulus $m\ge1$ and any sequence of real exponents $0<b_n<1$. There are strictly increasing primes $p_n\equiv1\bmod m$ such that at stage $n$:

- For each $2\le k\le n+1$, exactly $k$ positive indices $i$ satisfy $i+k<p_n$ and $i!\equiv(i+k)!\pmod{p_n}$.
- The number of missing nonzero residues is at least $\binom{n+2}{2}-1$.
- Every two distinct collisions of lengths at most $n+1$ have lower indices more than $p_n^{b_n}$ apart.

The proof recursively takes the least qualifying prime above its predecessor. For example $b_n=1-1/(n+2)$ approaches one. The deficit is quantified in the sequence index $n$. The proof supplies no upper bound on $p_n$ as a function of $n$. [Growing sequence and actual start distances](Erdos478GrowingSeparatedSequence.lean)

There is also a counting statement. Fix $L,m$, $0<b<1$ and $0<\alpha<1$. Every sufficiently large $(X^\alpha,X]$ contains at least $X^\alpha$ primes satisfying all three conclusions with length cap $L+1$, deficit $\binom{L+2}{2}-1$ and spacing $p^b$. For $L=6,m=12,b=1/2,\alpha=3/4$, this gives at least $X^{3/4}$ primes with 27 collisions of lengths two through seven, all starting more than $\sqrt p$ apart, and at least 27 missing nonzero residues. [Saturation and power-interval count](Erdos478SaturatedSeparatedPrimes.lean)

## Proof and comparison

Normalize the first collision to start at zero, and put $t=j-i$. The two factorial equalities produce a common root modulo $p$ of the integral polynomials $\prod_{h=1}^k(x+h)-1$ and $\prod_{h=1}^\ell(x+t+h)-1$. The earlier translated-gap proof gives a nonzero integer resultant for distinct configurations. In a span $H$ its absolute value is at most $(H+2)^{k\ell}$. The present argument multiplies those integers over all triples with $(k\ell)^2(t+1)\le M$, assigning 1 to the identical-pair case. Any exceptional prime divides this one positive integer $C_M$. There are at most $M/(k\ell)^2$ shifts in the row $(k,\ell)$. Summing the logarithms of the factors over rows gives
$$
\log C_M\le M\log(2M+2)(1+\log M)^2.
$$
Splitting the primes through $X$ at $\sqrt X$ and comparing the upper part with this single certificate proves the density bound. [Translated resultants](LocalFactorialSpacing.md) · [Normalized configurations](Erdos478SpacingCertificate.lean) · [Weighted product](Erdos478JointSpacingCertificate.lean) · [Harmonic estimate](Erdos478JointSpacingHarmonic.lean) · [Finite prime count](Erdos478SimultaneousSpacingCount.lean)

A separate rectangular count is stronger for removing exceptions from sparse splitting-prime families. Take $a,b\ge0$, $0<d=4a+b<1$ and integer multipliers $A,B\ge0$. Through any $X\ge A+B+2$, at most $(1+2(B+1)A^4/d)X^d$ primes have two distinct collisions of lengths at most $A\lfloor p^a\rfloor$ whose starts are at most $B\lfloor p^b\rfloor$ apart. For fixed $L$, specialize $a=0,A=L+1,B=1$. The notebook's prime-ideal Mertens estimate gives at least $X^r$ splitting primes in $(X^r,X]$ for each fixed $\max(\alpha,b)<r<1$. Removing $O_{L,b}(X^b)$ exceptions leaves the stated number of witnesses. [Finite rectangular estimate](Erdos478PolynomialPrimeCount.lean) · [Removing exceptions](Erdos478SpacingPowerIntervals.lean) · [Earlier splitting-prime counts](DeficitPowerIntervals.md) · [Endpoint correspondence](Erdos478FactorialEndpointCounts.lean)

Klurman and Munsch studied short-interval image lower bounds and the average global deficit. Grebennikov, Sagdeev, Semchankau and Vasilevskii proved global and long-interval image bounds. The earlier notebook gives a uniform exact formula for all primes when $(H+2)^{H^2}<p$, and power-scale estimates averaged over starting positions within each prime. The result above gives an exact formula at a power scale for all starts simultaneously outside a density-zero set of primes. [Klurman–Munsch](https://www.numdam.org/articles/10.5802/jtnb.974/) · [Grebennikov et al.](https://doi.org/10.4171/RMI/1422) · [Uniform logarithmic estimate](https://github.com/vincentkoc/solved-conjectures/pull/424) · [Averages over starts](https://github.com/vincentkoc/solved-conjectures/pull/434)

## Replay

From the notebook checkout, set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" Erdos478AllShortWindows Erdos478GrowingSeparatedSequence)` in the pinned Lean 4.33.1 environment. Both entry points include their full notebook dependency closures.
