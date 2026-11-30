# Polynomially bounded prime tests for the upper Lucas–Fibonacci orbit

Fix a height $X$ and put $E=(5X^2+44)^2$. For every $0\le y\le X$, the upper sequence $U_n=F_n+L_{n+1}$ hits $y$ modulo each prime at most
\[
P(X)=11+1600(E+1)^2(E+2)^2(8E)^2
\]
if and only if $y$ is an upper value or an odd-index lower value $F_k+L_{k-1}$ with $k\ge1$. The same cutoff works for the whole interval, and at most $2(\lfloor\log_2(X^2)\rfloor+1)+1$ values survive for $X\ge1$. At height zero there are no survivors. [Prime-modulus equivalence](HosoyaPolynomialPrimeDetectors.lean) · [Explicit count](HosoyaPrimeDetectorSurvivors.lean) · [Earlier all-prime closure](LucasFibonacciPrimeModulusClosure.lean)

The modulo-11 test determines the orientation of points on the two Pell diagonals. For a candidate $y\ge3$ outside both, set $A=5y^2+44$, $B=5y^2-44$, and $D=AB$. The Pell classification shows that $A$ and $B$ are nonsquares. Their product is a square only at the common orbit value $y=5$. A simultaneous nonresidue prime rules out both equations $x^2=5y^2\pm44$. For an upper survivor $U_n\le X$, the bound $2^n\le U_n^2$ gives $n\le\lfloor\log_2(X^2)\rfloor$. The lower value at index $m+2$ dominates $U_m$, which gives the second logarithmic count. [Pell discriminants](LucasFibonacciPellPrimeMass.lean) · [Upper-sequence growth](LucasFibonacciSmoothBlocks.lean)

## A bounded simultaneous nonresidue prime

For any positive nonsquares $A,B$ with $D=AB$ nonsquare and any $H\ge1$, write $W=8DH$. There exists a prime $q\nmid W$ for which both $A$ and $B$ are nonsquares modulo $q$ and
\[
q\le 1600(D+1)^2(D+2)^2 W^2 .
\]
The starting prime is obtained from qualitative Dirichlet in a specified reduced progression. The bound on the detecting prime comes from descending a norm and is independent of the size of that starting prime. [Bounded prime theorem](HosoyaBoundedPellPrime.lean) · [Qualitative congruence class](HosoyaSimultaneousNonresidues.lean)

At a sufficiently large prime $p$ where both symbols are negative, $D$ has a square root $r$ modulo $p$. The lattice of pairs with $x\equiv ry\bmod p$ has determinant $p$. A rational approximation to $r/p$ supplies a short primitive vector. The identity for the determinant and dot product supplies a second short basis vector, using $p\mid x^2-Dy^2$ and the nonsquareness of $D$. Rounding the two basis coordinates in a prescribed coset modulo $W$ gives a pair $(X_0,Y_0)$ near the positive horizontal axis. Its norm is $pN>0$, with $N\equiv p\bmod W$ and $N$ at most the asserted bound. [Short vector](HosoyaQuadraticCongruenceVector.lean) · [Basis estimate](HosoyaQuadraticWitnessBasis.lean) · [Coset approximation](HosoyaQuadraticAxisApproximation.lean) · [Norm bound](HosoyaSmallQuadraticNorm.lean)

The Jacobi symbol of $A$ at $N$ is negative. Select a prime $q\mid N$ at which its symbol is negative. If the symbol of $B$ is positive, $D$ is a nonsquare modulo $q$. This forces $q$ to divide both coordinates and $q^2\mid N$. Dividing the norm by $q^2$ preserves the negative Jacobi symbol and strictly reduces $N$. The descent ends at a prime where both symbols are negative. Every prime obtained this way is coprime to $W$. [Prime descent](HosoyaNormPrimeDescent.lean) · [Transfer of the character](HosoyaSmallNonresiduePrime.lean)

The pinned DeepMind conjecture asks whether infinitely many prime *values* occur in $U$. The finite tests here decide membership in its congruence closure, which includes the odd lower diagonal; the prime-value infinitude problem remains open. [Upstream source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

Direct enumeration of complete prime-modulus orbits for all 25,001 candidate heights through 25,000 left exactly the predicted 29 values. Prime 113 was necessary on that interval. Separate Legendre-symbol calculations checked 4,530 instances of the simultaneous nonresidue bound, including avoidance of all primes through 13.

Lean 4.33.1 rebuilt and independently kernel-replayed 21 notebook modules. The audit checked 23 named declarations. All 82 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`, and two were axiom-free. All 282 recursively compiler-resolved Formal Conjectures sources matched the pinned Git blobs, including the umbrella imports.

The live DeepMind declaration matched its pinned Git blob. Searches of the open and closed DeepMind and Open Math Agents issues and PRs and 26,956 Left to Solve records found no matching polynomial detector. The earlier all-prime equivalence tests an unbounded set of primes. The translated-interval estimate counts candidates at a polynomial cutoff without classifying them. [Original issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [All-prime closure](PrimeModulusClosure.md) · [Translated-interval count](https://github.com/vincentkoc/solved-conjectures/pull/923)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPrimeDetectorSurvivors)
~~~

Codex assisted with the formalization.
