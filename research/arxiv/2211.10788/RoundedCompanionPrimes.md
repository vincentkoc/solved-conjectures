# A logarithmic prime test for exact upper Lucas–Fibonacci values

Write $U_n=F_n+L_{n+1}$. A proposed value $a$ determines its own test companion $b$. Use $b=4,5,9,14$ at $a=1,4,5,9$ respectively, and $b=1$ at $a=0$. At every other $a$ take
\[
 b=\left\lfloor\frac{a+\lfloor\sqrt{5a^2}\rfloor+1}{2}\right\rfloor .
\]
This is nearest-integer rounding of $\tfrac{1+\sqrt5}{2}a$. On the genuine sequence the prescription gives $b=U_{n+1}$. [Rounded companion](HosoyaRoundedCompanion.lean)

For $Q<p\le2Q$ take just the primes $p\equiv111\bmod220$. A prime accepts $a$ if $(U_n,U_{n+1})\equiv(a,b)\bmod p$ for one common index $0\le n<p^2$. For every sufficiently large $Q$, every $0<\rho\le1$, and every $a$ satisfying
\[
 640\log(4(a+2))\le \rho Q,
\]
at least a fraction $\rho$ of the testing primes accept **if and only if** $a$ is an actual upper value. All the primes accept a genuine value. Thus at fixed $\rho$ the prime size grows only logarithmically with the candidate height. The proof asserts existence of an absolute lower threshold on $Q$ without assigning it a numerical value. [Band and fraction theorem](HosoyaRobustCompanionPrimes.lean.in) · [Finite index bound and exact prime-values reformulation](HosoyaFiniteCompanionTest.lean.in)

Testing $U_n\equiv a$ alone at every prime admits 3 and 31 even though neither is an upper value. Both cases are excluded by the companion criterion. The method estimates what simultaneous congruence observations can determine; direct integer Pell tests for exact membership already exist. DeepMind's question asks whether the accepted prime candidates form an infinite set. That infinitude remains open. [Single-coordinate prime tests](PolynomialPrimeDetectors.md) · [Exact Pell criterion](PellCriterion.md) · [Canonical upstream statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Why false candidates pass few primes

For an arbitrary increasing pair $(a,b)$, put $D=(b^2-ab-a^2)^2-121$. Every accepting prime divides $D$. If $D\ne0$, the product of the accepting primes is at most $|D|\le(b+4)^4$. This bounds their number times $\log Q$ by $4\log(b+4)$. When $D=0$, the increasing solutions belong to the two companion orbits from $(1,4)$ and $(2,5)$. On the specified prime class, 5 is a square while $-1$ and 11 are nonsquares. Equality of two consecutive residues forces equal norm signs, hence equal index parity. Comparing the even indexed coordinates then rules out the second orbit. [Norm defect](HosoyaCompanionNormDefect.lean) · [Integral orbits](LucasFibonacciDiagonalUnion.lean) · [Separation modulo primes](HosoyaCompanionOrbitSeparation.lean) · [Product bound](HosoyaCompanionPassingPrimes.lean)

The number of test primes is asymptotic to $Q/(80\log Q)$ by the fixed-progression prime number theorem. Its lower bound combines with the product estimate to give the stated threshold uniformly in the candidate. Rounding uses $(2b-a)^2-5a^2=\pm44$ on the genuine pairs. At large indices the gap between adjacent squares determines the rounded integer, and direct evaluation covers the small cases. [Prime supply](HosoyaDetectorPrimeSupply.lean.in) · [Wiener theorem at the source pin](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## A matching obstruction

For each integer $B$ there is an $a\le368\cdot16^B$ outside the entire upper sequence which passes at **every** prime through $B$ with its prescribed companion. Let $M$ be the product of those primes and $h=M+1$. Choose an upper value $U_n$ between $23h$ and $92h$. The scaled pair $(hU_n,hU_{n+1})$ still satisfies the rounding rule because $hU_n$ is large relative to its norm defect in the square equation. Modulo every prime dividing $M$ the pair equals the genuine pair. Its norm is $\pm11h^2$, so it cannot itself be genuine. The primorial bound $M\le4^B$ gives the height bound. This lower bound concerns arbitrary natural candidates, including composite ones. [Scaled-pair construction](HosoyaCompanionLogObstruction.lean)

The five testing primes between 3,000 and 6,000 were checked on all 1,000,001 candidates through one million. All five accepted the 28 upper values. Every other candidate passed at most one test. Independent calculations verified the scaled counterexamples for $1\le B\le100$, and tested 256,800 increasing pairs and 3,102 lower-orbit rejections.

Lean 4.33.1 rebuilt and independently kernel-replayed 54 notebook modules. All 367 axiom reports, including 53 named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. Three reports were axiom-free. All 283 recursively compiler-resolved Formal Conjectures sources matched the pinned Git blobs. The separate 15-module Wiener and Architect closure matched the frozen sources and prior kernel receipts.

The live source matched the pinned declaration. Open and closed DeepMind and Open Math Agents searches and 27,009 Left to Solve records yielded no matching paired logarithmic recognition theorem. The earlier polynomial cutoff tests a single coordinate, and the integral Pell test uses direct arithmetic on the input. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Single-coordinate cutoff](https://github.com/vincentkoc/solved-conjectures/pull/930)

Set `WIENER_ROOT` to the source and compiled object root from the [fixed-progression proof](../theta-sum/NATURAL-PRIME-MEAN.md). The isolated copy enables the three modules with external imports.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaDetectorPrimeSupply HosoyaRobustCompanionPrimes HosoyaFiniteCompanionTest; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaFiniteCompanionTest HosoyaCompanionLogObstruction
' sh "$WIENER_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
