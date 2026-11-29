# A finite test for prime parameters at polynomial Hosoya indices

Write $U_n=2F_n+F_{n+2}$ for the upper Hosoya sequence, with the same recurrence extended to signed indices. Fix $r\ge0$, $d,E>0$, an integer target $y$ and a monic integer polynomial $P$ of positive degree. For each modulus $M$ coprime to $E$, ask whether arbitrarily large primes $p$ satisfy $U_{r+dP(p)}\equiv y\bmod M$. The following criterion decides the conjunction of all those tests in terms of finite algebraic conditions. The canonical prime-values problem asks whether infinitely many distinct primes occur among the $U_n$ for natural $n$. Its infinitude remains open. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Criterion

Form the finite set of integers $w$ with $|w|\le |y|+r+2$ and $U_{r+dw}=y$. For each $w$, take the monic squarefree radical of $P-w$ over the rationals and remove the factor $X$ if present. The resulting polynomial $g$ has integral coefficients and $g(0)\ne0$. For a constant $g$ discard that fibre. Otherwise set $D=|\operatorname{Res}(g,g')\,g(0)|$. The target passes all the tests exactly when at least one fibre satisfies both conditions below. [Finite criterion](HosoyaPrimeParameterCriterion.lean) · [Integral radical](HosoyaIntegralSquarefreeRadical.lean) · [Removal of the zero root](HosoyaUnitRadical.lean)

- Every automorphism of the splitting field of $g$ over $\mathbb Q$ fixes some root of $g$. The root can depend on the automorphism.
- Among $0\le a<D^3$ there is an $a$ coprime to $D^3$ with $g(a)\equiv0\bmod D^3$.

For a constant polynomial $P=c$ the answer is simply $U_{r+dc}=y$. All these statements apply for every positive $E$. In particular, deleting finitely many testing primes from the output moduli preserves the criterion. The Lean result gives an equivalence and proves existence of the required squarefree representatives. The group condition uses the abstract splitting field. Computing that group is a separate step. [Constant case and existence of representatives](HosoyaPrimeParameterCriterion.lean)

## Why one fibre works

A successful prime parameter can depend on the output modulus. To obtain a single $w$ independent of the modulus, assign each failing fibre one obstruction, take their product, and use the signed-index recovery theorem on this product. A prime parameter larger than the product gives a unit at every assigned obstruction. Conversely, a unit root at every modulus and Dirichlet's theorem give arbitrarily large prime parameters in the required periodic classes. [Bilateral period and fibre selection](HosoyaBilateralPrimeFibres.lean) · [Unit roots and prime parameters](HosoyaPrimePolynomialRoots.lean)

The group condition supplies roots at the primes away from $D$. Its necessity follows from the Frobenius average of the indicator of automorphisms that fix no root, and its sufficiency from a Frobenius element realizing the local root count. For the primes dividing $D$, the integral resultant identity gives $Ag+Bg'=D$ with integral polynomials $A,B$. Starting at a unit root modulo $D^3$, a Newton correction gives roots modulo arbitrarily high powers of $D$ while preserving the unit class modulo $D$. The Chinese remainder theorem then combines the two sets of primes. Prime-intersectivity and its Galois and local criteria are classical. Lê and Spencer give the general procedure in §2, following Berend and Bilu. [Galois test](HosoyaGaloisUnitTest.lean) · [Resultant and regular primes](HosoyaBadPrimeModulus.lean) · [Integral lift](HosoyaBezoutRootLifts.lean) · [Local criterion](HosoyaPrimeRootContent.lean) · [Lê and Spencer](https://arxiv.org/abs/1309.2259) · [Berend and Bilu](https://doi.org/10.1090/S0002-9939-96-03210-8)

## Why the local modulus must depend on the polynomial

Take $P_h(X)=(X-2)((X-1)^2+2^{2h+1})$. This monic cubic has a unit root modulo a positive integer $m$ exactly when $2^{2h+2}\nmid m$. For the natural Hosoya indices $2+6P_h(p)$, every member of the family attains $5$ at the prime $p=2$. For each fixed $h$ and each $E>0$, some output modulus coprime to $E$ has only finitely many prime parameters giving $5$ modulo that modulus. In the opposite order of quantifiers, any fixed positive output modulus accepts arbitrarily large prime parameters for cubics with arbitrarily large $h$. Taking the product gives the same conclusion for every predetermined finite family of moduli. [Exact local depth](HosoyaCubicLocalDepth.lean) · [Natural-index conclusions](HosoyaCubicPrimePrecision.lean)

## Verification

Independent integer arithmetic checked 2,810 unit-root tests against the exact cubic threshold for $0\le h\le6$. Direct evaluation at primes through 20,000 confirmed the guaranteed progressions for output moduli 8, 35, 99 and 151. Lean proves the unbounded statements.

Lean 4.33.1 rebuilt and independently kernel-replayed 64 notebook proof modules and a separate audit module. All 246 axiom reports, including the 47 named declarations in the audit, used only `propext`, `Classical.choice` and `Quot.sound` or a subset. All 282 recursively resolved Formal Conjectures sources, including top-level imports, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`. Mathlib was pinned at `0df444a360eaa60ab8c11dca51a86af692955474`.

The current DeepMind file matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The live issue and statement PR concern infinitude of prime values. The OMA search and the 25,971-record Left to Solve response yielded no matching finite prime-parameter criterion. The earlier notebook results cover quadratic almost-prime parameters and quintic prime-parameter counterexamples. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier quadratic result](https://github.com/vincentkoc/solved-conjectures/pull/835) · [Earlier quintic result](https://github.com/vincentkoc/solved-conjectures/pull/841) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set the runner path and use the pinned Formal Conjectures environment.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPrimeParameterCriterion HosoyaCubicPrimePrecision)
~~~

Codex assisted with the formalization.