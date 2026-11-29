# Least degree of a Hosoya prime-parameter impostor

Write $U_z$ for the signed extension of the upper Hosoya sequence $U_n=F_n+L_{n+1}$. Fix an offset $r\ge0$, a step $d>0$, an integer target $y$, and a positive integer $E$. For **every monic integer polynomial of degree at most four**, the following are equivalent.

- For each positive $M$ coprime to $E$, some integer $x$ satisfies $U_{r+dP(x)}\equiv y\pmod M$.
- Some integer $x$ satisfies $U_{r+dP(x)}=y$.

If the value is missing, one permitted modulus rejects *all* signed integer parameters, including every prime. The parameters and the lower coefficients may be negative. Constants and repeated factors are included. [Local–global theorem](HosoyaLowDegreeFibreTests.lean) · [Signed parameter recovery](HosoyaSignedFibreRecovery.lean) · [Canonical upper-diagonal question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

**Five is the exact threshold.** For the actual value $5$ at offset two and step one, Lean proves that $5$ is the least degree of a monic $P$ such that every modulus has arbitrarily large prime-parameter hits, while $U_{2+P(x)}\ne5$ for every integer $x$. The upper witness is the earlier $(X^3+19)(X^2+X+1)$. The lower bound handles both signed indices of value $5$ simultaneously. The canonical conjecture asks whether infinitely many *values* $U_n$ are prime. [Least-degree statement](HosoyaPrimeImpostorDegree.lean) · [Quintic witness](HosoyaFiveQuinticTests.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

## Obstruction primes

A nonconstant rootless monic integer polynomial $f$ of degree at most four has an ordinary limiting proportion of obstruction primes of at least $1/4$. An obstruction prime $p$ means that $f$ has no root in $\mathbb F_p$. The denominator is the number of all primes up to the same cutoff. This density applies to the index fibre $f=P-w$. The rejecting modulus for the Hosoya value may be composite. [Natural prime-count limit](HosoyaQuarticObstructionDensity.lean.in) · [Factorization by degree](HosoyaQuarticRootObstruction.lean) · [Prime-root observations](../../erdos/478/Erdos478GaloisObservables.lean)

For an irreducible of degree $m\ge2$, let $a$ count the roots fixed by a uniformly chosen Galois automorphism. Transitivity gives $\mathbb E a=1$. The action on ordered pairs has at least two orbits, the diagonal and an orbit off it, so $\mathbb E a^2\ge2$. The pointwise inequality $a^2-(m+1)a+m\le m\mathbf1_{a=0}$ gives the lower bound $1/m$. The other possible factorization is a pair of irreducible quadratics, which may coincide. Each fixed-root count is zero or two. Four times their joint absence indicator equals $4-2a-2b+ab$. The product action has at least one orbit, giving $\mathbb E(ab)\ge1$. The joint prime-root law transfers these uniform averages to prime counts. [Transitive action](HosoyaTransitiveRootObstruction.lean) · [Quadratic pair](HosoyaQuadraticPairObstruction.lean) · [Irreducible root actions](HosoyaIrreducibleRootActions.lean) · [Prime-average limits](HosoyaPolynomialAbsenceLimits.lean)

Berend and Bilu already identified five as the minimum degree for an ordinary intersective polynomial without a rational root. The Hosoya assertion concerns a recurrence value with several possible signed indices and prime-parameter tests. For each bounded signed fibre $w$ yielding $y$, take a prime obstructing $P-w$. Multiply them to obtain an index modulus. A coprime Hosoya detector for that product recovers the same parameter class from any claimed hit. Periodicity lifts negative parameters before recovery. This produces one common rejecting modulus even when different signed indices could account for different tests. [Berend and Bilu](https://doi.org/10.1090/S0002-9939-96-03210-8) · [Bounded parameters](HosoyaBoundedParameterRecovery.lean) · [Coprime detectors](HosoyaCoprimeLucasTower.lean)

## Verification

Among all monic polynomials of degrees one through four with lower coefficients from $-2$ through $2$, an exact integer-root check found 0, 15, 72 and 383 rootless polynomials by degree. The largest least obstruction prime was 17, attained by $X^3-2X^2-2X-2$. For $(X^2+1)(X^2-2)$, independent residue enumeration found 168 obstruction primes among the 669 primes through 5000, exactly the tested primes congruent to 3 modulo 8.

Lean 4.33.1 rebuilt and independently kernel-replayed all 67 notebook modules, including the named audit. All 232 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`, and covered the 31 named declarations in the audit. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The density proof used 197 external sources of the pinned prime ideal theorem closure, with matching source fingerprints and independently replayed objects.

The canonical Lucas–Fibonacci declaration matched its live source blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The DeepMind issue and formalization concern infinitude of the upper diagonal's prime values. The live Open Math Agents and Left to Solve searches returned no matching low-degree result. The earlier personal quintic construction supplies sharpness here. Berend and Bilu established the degree-five threshold for integral polynomials with a root modulo every integer. [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier quintic example](https://github.com/vincentkoc/solved-conjectures/pull/841) · [Berend–Bilu](https://doi.org/10.1090/S0002-9939-96-03210-8) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Use the focused notebook replay for `HosoyaPrimeImpostorDegree`. The ordinary density uses the same 197-module external prime ideal theorem closure as the Erdős 478 natural-density adapter. The optional `--archive` accepts the pinned source tarball. [Density driver](replay-quartic-hosoya-density) · [Prime ideal theorem adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

~~~sh
runner="$PWD/research/arxiv/2211.10788/replay-quartic-hosoya-density"
(cd "$FC" && lake env python3 "$runner")
~~~

Codex assisted with the formalization.