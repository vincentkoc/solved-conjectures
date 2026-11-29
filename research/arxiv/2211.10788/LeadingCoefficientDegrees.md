# Least degree at each positive leading coefficient

Fix positive integers $A$ and $E$. For an integer polynomial $P$ of leading coefficient $A$, evaluate the canonical upper Hosoya sequence $U$ at the natural index $\max(0,2+6P(x))$. Ask for both of the following properties.

- For every positive modulus $m$ coprime to $E$, arbitrarily large prime inputs $p$ give $U_{\max(0,2+6P(p))}\equiv5\pmod m$.
- Every integer input $x$ gives a value different from $5$.

The least possible degree of $P$ is **5** for $A=1$, **3** for a nontrivial prime power $A$, and **2** when $A$ has at least two distinct prime factors. This holds for every $E>0$. It describes congruence tests for the fixed prime $5$. Infinitude of the distinct prime values of the unrestricted sequence remains open. [Degree theorem](HosoyaLeadingCoefficientDegrees.lean) · [Pinned sequence and prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## From prime inputs to polynomial roots

The signed indices with value 5 are $2$ and $-3$. Only $2$ is congruent to $2$ modulo 6, and $U_0=1$, so truncating a negative index never produces 5. Thus an integer input attains 5 exactly when it is a root of $P$. At large positive inputs $P$ is nonnegative. The signed fibre theorem now identifies the cofinal output tests with the existence of a unit root of $P$ modulo each positive input modulus. This equivalence also accounts for the deletion of the primes dividing $E$ from the output tests. [Natural and signed indices](HosoyaNaturalPolynomialTests.lean) · [Fibre above 5](HosoyaFiveQuinticTests.lean) · [Signed fibre theorem](HosoyaBilateralPrimeFibres.lean)

## Degrees two and three

If $A=ab$ with $a,b>1$ coprime, use $(aX-1)(bX-1)$. At each prime power one of $a,b$ is invertible, and its inverse is a unit root. The Chinese remainder theorem combines the roots. A linear polynomial with roots modulo every positive modulus already has an integer root. [Quadratic construction](HosoyaNonmonicLocalWitnesses.lean) · [Degree and integer-root checks](HosoyaNonmonicWitnessDegrees.lean) · [Lower bounds](HosoyaNonmonicRootThreshold.lean)

For every $A>1$, the cubic $(AX-1)(X^2-X+A)$ has no integer root. At primes away from $A$ the first factor gives a unit root. At $q\mid A$, write $f(z)=z^2-z+A$. Start at $1$ and replace $z$ by $z-f(z)$. The identity $f(z-f(z))=f(z)(2-2z+f(z))$ gains at least one power of $q$ at each step and preserves $z\equiv1\pmod q$. [Cubic unit roots](HosoyaNonmonicLocalWitnesses.lean)

For $A=q^e$, a quadratic $AX^2+bX+c$ with roots modulo all positive integers gives local roots of the monic polynomial $Y^2+bY+Ac$ at $Y=Ax$. The monic obstruction supplies an integer root $s$ of the latter, and $t=-b-s$ is its other root. Testing the original quadratic modulo $A^2$ supplies $x$ such that $A^2$ divides $(Ax-s)(Ax-t)$. As $A$ is a prime power, $A$ divides at least one factor. Hence $s/A$ or $t/A$ is an integer root of the original quadratic. At $A=1$, the earlier monic obstruction through degree four and the quintic example give the endpoint. [Prime-power lower bound](HosoyaPrimePowerQuadraticRoots.lean) · [Monic lower bound and quintic](HosoyaMonicImpostorWitness.lean)

Zhang classifies quadratic and cubic polynomials with ordinary local roots in Propositions 2.3 and 5.2. Example 5.3 gives the $A=2$ cubic above up to the change $X\mapsto-X$ and an overall sign. Lê and Spencer treat the requirement of a unit root at every modulus. The theorem here formalizes the leading-coefficient threshold with those unit conditions, cofinal prime inputs and the canonical Hosoya output tests. [Zhang](https://arxiv.org/pdf/2608.13388#page=11) · [Lê and Spencer, §2](https://arxiv.org/abs/1309.2259)

## Checks and replay

For $2\le A\le60$, direct residue enumeration checked 11,904 unit-root congruences, 11,253 nonzero integer evaluations and 372 congruences computed from the periodic canonical recurrence.

Lean 4.33.1 rebuilt and independently kernel-replayed 71 notebook modules including a declaration audit. All 233 axiom reports, covering 31 explicitly named declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. One report was axiom-free. The recursive source audit matched 282 Formal Conjectures sources, including top-level imports, to `f606af160664c5a10952e9a957b100a1cd45bbeb`. Mathlib was fixed at `0df444a360eaa60ab8c11dca51a86af692955474`.

The pinned Lucas–Fibonacci source matches the live DeepMind blob. The live issue and its statement PR concern prime values of the canonical sum. The searches of Open Math Agents and 26,261 Left to Solve records found no matching declaration. Earlier notebook results treat the monic minimum and polynomial factor counts. The present theorem determines the minimum degree at every positive leading coefficient. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier factor-budget result](https://github.com/vincentkoc/solved-conjectures/pull/863) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaLeadingCoefficientDegrees)
~~~

Codex assisted with the formalization.
