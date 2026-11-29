# Prime-factor budgets on polynomial Hosoya subsequences

Let $U_n=F_n+L_{n+1}$ be the upper Hosoya sequence. For $s\ge0$ put $a=5^s$ and define
\[
Q_s(X)=(X^3+19a^3)(X^2+aX+a^2).
\]
The index $2+Q_s(X)$ is monic of degree five. Fix $k\ge0$ and $E>0$. For every positive modulus $M$ coprime to $E$, there are arbitrarily large positive $n$ with exactly $k$ prime factors counted with multiplicity and
\[
 U_{2+Q_s(n)}\equiv 5\pmod M
\]
**if and only if $s<k$**. The same criterion holds if the parameter only has to exist at each modulus. Thus when $k\le s$, a single allowed modulus excludes every such parameter. Yet no integer parameter gives $U_{2+Q_s(n)}=5$, even on the bilateral extension. This separates every pair of successive factor budgets at the same prime output, with the index degree fixed. [Exact hierarchy and scope](HosoyaFivePrimeFactorHierarchy.lean) · [Quintic divisibility](HosoyaQuinticBudgetDepth.lean) · [Canonical sequence and original prime-values problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

The proof uses the exact equality $Q_s(5^s u)=5^{5s}Q_0(u)$. Conversely $5^{5s}\mid Q_s(n)$ forces $5^s\mid n$, by reduction modulo 5 and induction. A cofinal parameter therefore needs one more prime factor after paying the cost $s$. The quintic $Q_0$ has unit roots at every modulus and Dirichlet supplies the spare prime factors. The only signed indices above 5 are 2 and $-3$. At positive depth the alternative $Q_s(n)\equiv-5\bmod25$ is impossible. At depth zero the bilateral exclusion follows from the base quintic theorem. [Base quintic](QuinticPrimeParameterImpostors.md) · [Unit representatives with a prescribed number of factors](HosoyaPolynomialFactorBudgets.lean)

## Finite criterion in arbitrary degree

Fix a monic integral polynomial $P$ of positive degree, offset $r\ge0$, stride $d>0$ and an integer target $y$. Write $U_z$ also for the signed recurrence. For each bounded target fibre $U_{r+dw}=y$, take the monic separable radical $g$ of $P-w$ with any factor $X$ removed. The earlier reduction theorem supplies these representatives for every such $P$. A cofinal parameter with exactly $k$ factors passes all allowed output tests precisely when at least one fibre satisfies these three conditions.

1. The polynomial $g$ has positive degree.
2. Every automorphism in the splitting-field Galois group fixes a root of $g$.
3. For some positive $b\mid |g(0)|$ with $\Omega(b)<k$, write $D=|\operatorname{Res}(g,g')g(0)|$. There is a unit residue $u$ modulo $(bD)^3$ with $g(bu)\equiv0\bmod (bD)^3$.

The group is the same for all candidate divisors of a fibre. The last condition is a finite residue search. At $k=1$, only $b=1$ is affordable, recovering the prime-parameter criterion. This generalizes the quadratic gcd criterion to non-split fibres of arbitrary degree. [Orbit theorem](HosoyaFactorBudgetTests.lean) · [Finite criterion](HosoyaFiniteFactorBudget.lean) · [Radical representatives](PolynomialPrimeParameterCriterion.md) · [Quadratic case](QuadraticPrimeParameterTests.md)

For nonzero $g(0)$, set $t=|g(0)|$ and suppose $mt\mid g(n)$ with $n>t$. Then $b=\gcd(n,mt)$ divides $g(0)$ because $g(n)\equiv g(0)\bmod b$. Dividing $n$ by $b$ leaves a unit modulo $m$. Choosing one obstructing modulus for each affordable divisor and taking their product proves that a single divisor works for every test. For the radical step, a parameter of budget $k$ contributes at most $k$ powers of any prime, so testing a sufficiently high power of each modulus removes any factors of $X$ and repeated factors. The Bézout constant of $g$ gives a Bézout constant $bD$ for the possibly nonmonic polynomial $g(bX)$. [Extraction of the fixed divisor](HosoyaBudgetedResidues.lean) · [Removal of repeated factors and parameter powers](HosoyaBudgetedRadical.lean) · [Scaled Bézout certificate](HosoyaScaledRootCertificate.lean)

Berend and Bilu give the classical root-group criterion for ordinary intersectivity. Lê and Spencer discuss unit roots and prime arguments. The results above concern a prescribed factor count in the parameter and its transfer to the Hosoya orbit. The original question about infinitely many distinct prime values of $U_n$ remains open. [Berend and Bilu](https://doi.org/10.1090/S0002-9939-96-03210-8) · [Lê and Spencer](https://arxiv.org/abs/1309.2259) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Verification

Independent integer arithmetic checked 1,800 congruences of the canonical recurrence for $1\le M\le120$, $0\le s\le4$ and $s+1\le k\le s+3$. A further 80,004 signed inputs tested the forcing equivalence at depths one through four. The endpoint can be replayed from the pinned Formal Conjectures Lake environment. [Notebook replay](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaFivePrimeFactorHierarchy)
~~~

The clean replay kernel-checked 80 notebook modules. All 272 axiom reports, including 37 explicitly audited declarations, use at most `propext`, `Classical.choice` and `Quot.sound`. The recursive source audit matched 282 compiler-resolved Formal Conjectures source files to the pinned commit.

The current DeepMind file matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Its issue and statement PR ask for infinitely many distinct prime values. Open Math Agents and the 26,071-record Left to Solve response yielded no matching factor-budget characterization. The earlier notebook results treat quadratic almost-prime parameters, quintic prime-parameter examples and the monic prime-parameter criterion. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Quadratic almost-prime parameters](https://github.com/vincentkoc/solved-conjectures/pull/835) · [Quintic examples](https://github.com/vincentkoc/solved-conjectures/pull/841) · [Monic prime-parameter criterion](https://github.com/vincentkoc/solved-conjectures/pull/856) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
