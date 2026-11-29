# Prime divisors on the inert residue classes

Let $U_n=2F_n+F_{n+2}$ and $V_{n+2}=2F_{n+2}+F_n$ for $n\ge0$. Among **all** rational primes up to $X$, count those for which $5$ is a nonsquare modulo $p$ and $p$ divides some term of either sequence. Their upper relative density is at most
$$
\delta_-=\frac{61504}{112115}S_{\rm St}\ \approx\ 0.31595988,\qquad
S_{\rm St}=\prod_{\ell\ {\rm prime}}\left(1-\frac{\ell}{\ell^3-1}\right).
$$
The Lean theorem gives an eventual strict upper bound for every real $c>\delta_-$. For $p>11$, the primes counted lie in the two inert classes $p\equiv2,3\pmod5$. The two diagonals have identical prime support. [Unconditional bound](HosoyaInertOrdinary.lean.in) · [Residue classes](HosoyaInertFive.lean) · [Equality of the two supports](HosoyaDicksonPrimeSupport.lean)

Moree and Stevenhagen give the density of the Lagarias sequence with initial values $3,1$ under GRH. Its tail starts at $U_0=1$. They compute the inert contribution as $(61504/112115)S_{\rm St}$ and the split contribution as $(712671/1569610)S_{\rm St}$. The upper bound and finite counts here are unconditional. Equality for actual inert prime divisors is equivalent to the tail estimate below. [Moree and Stevenhagen, §4, pp. 8–9](https://arxiv.org/pdf/math/9912253#page=9) · [Earlier unconditional bound across both residue types](QuarticOddEulerProduct.md)

## What a missing prime must witness

Write $D_k$ for the Dickson polynomial with parameter one. Say a degree $k$ fails at $p$ if $D_k(x)=-3$ has a solution modulo $p$ but $11D_k(y)=27$ has none. For **every** prime $p>11$, missing both diagonals is equivalent to failure at some prime power. The earlier test quantified over all degrees. To reduce to prime powers, lift the common trace to a nonzero element $u$ in an algebraic closure of the prime field. At a regular trace $t\ne\pm2$, Frobenius either fixes $u$ or sends it to its inverse. Every root of $u$ with rational trace obeys the same rule. In the resulting torus, Bézout's identity combines an $a$th root and a $b$th root of $u$ into an $ab$th root whenever $\gcd(a,b)=1$. Its trace descends to the prime field. [Coprime-degree preimages](HosoyaInertCoprimePreimages.lean) · [Prime-power criterion](HosoyaInertPrimePowerSupport.lean)

For an inert $p>11$, **some power of two fails if and only if** $-1$ is a square and $11$ is a nonsquare modulo $p$. To see why a higher obstruction cannot first appear, use $D_2(x)=x^2-2$. If $-1$ is a square and $y^2-4$ is a nonsquare, one of $2+y$ and $2-y$ is a square. Thus either $y$ or $-y$ lifts one more step. At an even degree the two signs have the same Dickson value. The target discriminant $(27/11)^2-4=5(7/11)^2$ is a nonsquare here. Also, no power of five can fail, because neither $p-1$ nor $p+1$ is divisible by five. [Dyadic lifting](HosoyaInertDyadicTorus.lean) · [Fifth-power tests](HosoyaInertFive.lean)

## Finite counts and the remaining tail

Fix a positive integer $k$ and a finite set $S$ of odd primes containing 5 and 11. Sift for inert primes that pass the quadratic test and every test at $\ell^e$ for $\ell\in S$, $1\le e\le k$. With $b_\ell(k)=\ell(1-\ell^{-3k})/(\ell^3-1)$, this set has relative natural density
$$
\frac{3-2b_{11}(k)}8\prod_{\ell\in S\setminus\{5,11\}}\bigl(1-b_\ell(k)\bigr).
$$
The quadratic signs give the weight $(1-\chi_5)(3-\chi_{11})/8$ on the odd affine action. The factor at five is one, and the factor at eleven is $3-2b_{11}(k)$. At depth one with $S=\{5,11\}$ the density is $361/968$. A direct count gives 90,250 survivors among 242,000 signed affine states. At depth two with $S=\{3,5,11\}$, enumerating fixed-point conditions at both powers in each affine group gives the local factors $215/243$, $1$ and $480489/161051$. Their product divided by eight gives $34435045/104361048$. [Character calculation](HosoyaInertQuadraticSigns.lean) · [Prime average](HosoyaInertPrimeLaw.lean) · [Local factors](HosoyaInertCRT.lean) · [Finite-depth counts](HosoyaInertTruncations.lean)

Taking every exponent at the same finite $S$ replaces $b_\ell(k)$ with $b_\ell=\ell/(\ell^3-1)$. The resulting density is $(61504/156961)\prod_{\ell\in S}(1-b_\ell)$. Taking the infimum over finite $S$ gives $\delta_-$. [All powers at finite $S$](HosoyaInertTowers.lean) · [Euler factors](HosoyaInertEulerProduct.lean)

Define the tail for $S$ to be the inert primes that pass these complete tests and the quadratic test, yet fail a test at some power of an odd prime $\ell\notin S$, $\ell\ne5$. This is precisely the set of sifted primes missing the sequence. **The actual inert divisor share tends to $\delta_-$ if and only if, for every $\varepsilon>0$, some finite $S$ makes the tail share eventually smaller than $\varepsilon$.** The statement isolates the uniform estimate remaining after all finite densities have been computed. [Exact partition](HosoyaInertSieveTail.lean) · [Density equivalence](HosoyaInertOrdinary.lean.in)

A separate computation enumerated the complete recurrence orbits at all 153 inert primes $11<p\le2000$. The diagonals agreed at each prime. Of the 62 primes that missed both, 42 failed the quadratic test. Nineteen passed the quadratic and all 5- and 11-power tests and failed at another odd prime. For example, 47 failed at 3 and 307 at 7.

## Canonical question and replay

Ching, Flórez, Luca, Mukherjee and Saunders ask whether infinitely many primes occur as whole values of $U_n$. DeepMind's pinned declaration quantifies over primes equal to $U_n$ for some natural $n$. That question remains open. [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788#page=2) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

In the pinned Lean 4.33.1 environment, set `runner="$PWD/scripts/replay-research"` in the notebook root and run `(cd "$FC" && lake env python3 "$runner" HosoyaInertSieveTail)`. For the ordinary density and the tail equivalence, materialize `HosoyaInertOrdinary.lean.in` in the analytic snapshot alongside the existing two templates and run the same checker with the two pinned external packages. [Snapshot setup](PrimaryTowerDensity.md#scope-and-replay) · [Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)

```sh
ordinary="$snapshot/research/arxiv/2211.10788/HosoyaInertOrdinary.lean"
cp "$ordinary.in" "$ordinary"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaInertOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 independently rebuilt and kernel-replayed 155 notebook modules. All 283 transitive Formal Conjectures sources matched the pin. The 26 named axiom reports in the twelve new proof files used only `propext`, `Classical.choice` and `Quot.sound`. The pinned Tau Ceti source digest covered 197 modules. The 15 PNT+/Architect source blobs matched their immutable revisions, and the objects matched the independently replayed copies.

Codex assisted with this formalization.
