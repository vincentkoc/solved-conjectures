# Prime divisors of the Lucas–Fibonacci sum from a short coindex estimate

Put $U_n=2F_n+F_{n+2}$. For a prime $p>11$, let $\rho_p$ be its Fibonacci rank of apparition and let $I_p=M_p/\rho_p$, where $M_p$ is the unique member of $\{p-1,p+1\}$ divisible by $\rho_p$. For an integer $q\ge1$, one can test $q\mid I_p$ using two ordinary Fibonacci congruences. It holds exactly when some $m\in\{p-1,p+1\}$ satisfies $q\mid m$ and $F_{m/q}\equiv0\pmod p$. [Rank test](HosoyaCoindexRankTest.lean) · [Torus coindex](HosoyaDicksonPrimeSupport.lean)

Write $R_q(X)$ for the number of primes $11<p\le X$ passing that test, and $z(X)=\lfloor\sqrt X/(\log X)^4\rfloor$. The following two statements concern ordinary counts with denominator $\pi(X)$.

* **Unconditionally**, the proportion of primes with a prime factor $q>z(X)$ in $I_p$ tends to zero. This includes both split and inert primes. [Moving cutoff](HosoyaGlobalRankTail.lean.in)
* **Conditionally**, suppose there is a constant $C\ge0$ such that for all sufficiently large $X$ and all primes $11<q\le z(X)$,
  \[
  R_q(X)\le \frac{CX}{q(q-1)\log X}+C\sqrt X(\log X)^2 .
  \]
  Then the primes dividing some $U_n$ have relative natural density
  \[
  \frac{1573727}{1569610}\prod_{\ell\ {\rm prime}}\left(1-\frac{\ell}{\ell^3-1}\right).
  \]
  The numerator counts distinct prime divisors. Moree and Stevenhagen obtained this density for the Lagarias sequence under GRH. The uniform short-range estimate above is an explicit hypothesis in Lean. Its derivation from GRH and the infinitude of prime **values** of $U_n$ remain open here. [Exact density theorem for the canonical sequence](HosoyaGlobalRankDensity.lean.in) · [Moree and Stevenhagen, §§3–4](https://arxiv.org/pdf/math/9912253#page=8) · [Pinned DeepMind prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Proof

For a regular prime, $\rho_p$ cannot divide both neighbors of $p$, since then it divides 2 and $p$ divides $F_2=1$. The Dickson-polynomial criterion for a prime divisor of $U_n$ can be tested just at the prime powers dividing $I_p$. Indeed, the source coordinate admits an $I_p$-preimage. For coprime factors of $I_p$, two target preimages combine to a preimage for the product. An inert prime passing a finite set of odd-prime tests while missing the sequence therefore has an odd prime factor of $I_p$ outside that set. [Coprime preimage argument](HosoyaCoindexLocalCover.lean) · [Inert sieve criterion](HosoyaInertOrdinary.lean.in)

In the middle range $z(X)<q\le\sqrt X(\log X)^2$, handle $p\equiv-1\bmod q$ by a progression sieve. Counting the surviving primes for any fixed residue uses the same Selberg denominator and a CRT remainder of absolute value at most one. Summing over the middle window gives $o(X/\log X)$. The earlier plus-residue bound handles $p\equiv1\bmod q$. At larger $q$, the Fibonacci rank is at most $2\sqrt X/(\log X)^2$, and a product of positive Fibonacci numbers bounds the total number of such prime divisors. [Progression sieve](HosoyaRankProgressionSieve.lean.in) · [Negative residue window](HosoyaInertRankWindow.lean.in) · [Both rank ranges](HosoyaGlobalRankRanges.lean.in) · [Small-rank prime factors](HosoyaSmallRankPrimeFactors.lean)

Under the stated estimate the short-range main terms beyond a fixed $Y$ sum to at most $CX/(Y\log X)$, with an additional $CX/(\log X)^2$ from the individual errors. Letting $Y$ grow controls the inert sieve loss. The same estimate bounds the split source count by inclusion. The split and inert contributions have coefficients $712671/1569610$ and $61504/112115$, respectively, against the same product. The support equivalence for the two Hosoya diagonals identifies their union with the prime divisors of $U_n$. [Split criterion](SplitDivisorSourceCriterion.md) · [Short-range summation](HosoyaSplitSourceTail.lean.in) · [Density of the union](HosoyaGlobalRankDensity.lean.in)

## Verification and replay

Independent integer arithmetic checked 184,170 rank comparisons at all 246 regular primes through 1,600, for every integer $1\le q\le p+2$. Complete recurrence orbits matched the Dickson coindex test at all of them, with 64 split and 75 inert prime divisors.

Use the two pinned external inputs. The Tau Ceti and simultaneous-primitive-roots objects come from the port's lean directory. The fixed-progression theorem and its Architect dependency use the independently checked Wiener build. The dependency graph selects no PrimeNumberTheoremAnd modules from the port. [Pinned port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Pinned Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Wiener replay setup](../theta-sum/NATURAL-PRIME-MEAN.md)

~~~sh
(cd "$PORT_LEAN" && lake build SimultaneousPrimitiveRoots.Hooley.GRHMain \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaInertOrdinary HosoyaSplitOrdinaryDivisors HosoyaTowerOrdinaryDensity \
  HosoyaRankProgressionSieve HosoyaInertRankWindow HosoyaGlobalRankRanges \
  HosoyaGlobalRankTail HosoyaGlobalRankDensity HosoyaSplitSourceTail \
  HosoyaSplitTailProportion HosoyaSplitObstructionRanges HosoyaSplitDensityFromSourceBounds; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$2:$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$2:$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" HosoyaGlobalRankDensity
' sh "$PORT_LEAN" "$WIENER_ROOT" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 287 notebook modules, including an audit of 36 named declarations. All 1,033 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`, and 9 reports were axiom-free. All 283 recursively compiler-resolved Formal Conjectures sources, including the top-level imports, matched the pin.

The pinned prime-values declaration matched the live DeepMind file. The issue and statement PR are the two DeepMind matches. Open Math Agents had no matching item, and 26,340 Left to Solve entries included no matching declaration. The notebook's earlier upper bound and split-prime reduction leave the inert moving range and the combined relative natural density to the argument here. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Prior upper bound](https://github.com/vincentkoc/solved-conjectures/pull/772) · [Split-prime reduction](https://github.com/vincentkoc/solved-conjectures/pull/870)

Codex assisted with the formalization.
