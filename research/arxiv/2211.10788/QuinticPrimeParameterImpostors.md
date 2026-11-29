# A prime Hosoya value with no integer parameter on a quintic subsequence

Let $U_n=F_n+L_{n+1}$, extend it to $\mathbb Z$ by the same recurrence, and set $F_a(t)=(t^3+a)(t^2+t+1)$. For every modulus $M>0$ and bound $B$ there is a prime $p>B$ such that
\[
U_{2+F_{19}(p)}\equiv5\pmod M.
\]
Yet $U_{2+F_{19}(t)}\ne5$ for every $t\in\mathbb Z$. The index polynomial is monic and takes nonnegative values at all natural arguments. Infinitely many distinct prime constants $a$ give the same failure, with arbitrarily large prime witnesses even after excluding moduli sharing a divisor with any prescribed positive integer. At the earlier pronic indices the exceptional prime 5 has an ordinary nonprime parameter. Here even the bilateral index map misses it. The original upper sequence does take the prime value $U_2=5$. Infinitude of its prime values remains open. [Explicit counterexample and infinite family](HosoyaFiveQuinticTests.lean) · [Pronic indices](QuadraticPrimeParameterTests.md) · [Pinned upstream definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Which constants work

For any signed constant $a$, arbitrarily large primes solve $F_a(p)\equiv0$ modulo every positive integer if and only if

- $a\equiv 1$ or $-1\pmod 9$, and
- every prime divisor of $a$ is $1\pmod 3$.

For odd natural $a$ the same criterion is necessary and sufficient for all the cofinal prime-parameter tests of the actual candidate 5 on the unscaled subsequence $U_{2+F_a(p)}$. For every positive $a$, there is a bilateral integer parameter giving 5 exactly when $a$ is a cube. In particular each prime $a\equiv1\pmod9$ gives a false positive. The fibres of the bilateral recurrence above 5 consist of the indices $2$ and $-3$. An odd prime parameter and odd constant give an even $F_a(p)$, excluding the second fibre at the level of parameter limits. Also $F_a(t)=-5$ is impossible at an integer $t$ for $a>0$. Its positive quadratic factor would have to divide 5, leaving only four small arguments to check. [Classification](HosoyaQuinticClassification.lean) · [Bilateral fibre](HosoyaFiveQuinticTests.lean)

For arbitrary $r\ge0$ and step $d>0$, every constant meeting the criterion gives cofinal prime-parameter tests for $U_r$ along $U_{r+dF_a(p)}$. When $d>U_r+r+2$, the criterion is necessary as well and occurrence on the bilateral subsequence is equivalent to $a$ being a cube. The bound $|z|\le |U_z|+2$ isolates the parameter fibre at zero. For positive $a$ the natural subsequence begins strictly above $U_r$. These theorems allow the deletion of every testing modulus sharing a prime with a fixed $E>0$. [Affine tests and signed occurrence](HosoyaQuinticPrimeTests.lean) · [Bound on bilateral indices](HosoyaBoundedParameterRecovery.lean)

## Local proof

At a prime $\ell\equiv2\pmod3$, cubing permutes the units modulo $\ell^e$. If $\ell\nmid a$, the cubic factor therefore has a unit root at every power. At a prime $\ell\equiv1\pmod3$, an element of order three in the unit group supplies a root of the quadratic factor. If that prime divides $a$, every unit root modulo $\ell$ must come from this quadratic factor. Its nontrivial cube root forces $3\mid\ell-1$ for $\ell\ne3$. At 3, a unit root of the product modulo 27 already forces $a\equiv\pm1\bmod9$. Conversely a cube root at level 9 lifts through all powers by a correction divisible by $3^{e-1}$ at level $3^e$. CRT combines the independently chosen unit classes and Dirichlet supplies arbitrarily large prime representatives. [Unit groups](HosoyaQuinticUnitGroups.lean) · [Singular lift at three](HosoyaQuinticThreeAdic.lean) · [Prime parameters and CRT](HosoyaQuinticPrimeRoots.lean)

This uses classical intersective-polynomial arithmetic. Berend and Bilu give a criterion for ordinary intersectivity, Lê and Spencer discuss intersectivity at unit arguments, and Banks classifies ordinary strongly intersective polynomials of degrees five through ten. The declarations here concern the explicit unit-root family and its transfer to the canonical Hosoya sequence. [Berend and Bilu](https://doi.org/10.1090/S0002-9939-96-03210-8) · [Lê and Spencer](https://home.olemiss.edu/~leth/papers/intersective_polynomials_II_2.pdf) · [Banks](https://uwspace.uwaterloo.ca/items/baef0bb0-3712-4117-81b5-c068944ae100/full)

## Verification

Independent enumeration tested all 161 constants from $-80$ through $80$ against every modulus from 1 through 192. The 30,912 tests left precisely the eight constants predicted in that range. Replay the endpoint from the pinned Formal Conjectures Lake environment. [Notebook replay](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaFiveQuinticTests)
~~~

Lean 4.33.1 rebuilt 21 proof modules and a separate audit module from frozen sources. All 22 passed independent kernel replay. All 91 axiom reports, including the 24 explicitly audited declarations, used only `propext`, `Classical.choice` and `Quot.sound` or a subset. All 282 recursively resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The live canonical source matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of DeepMind and Open Math Agents covered the problem identifier, the declaration and quintic unit-root terms. Left to Solve had no entry matching the problem. The earlier personal quintic results concern fifth-power divisor tests. The earlier polynomial-index result treats monic quadratics. [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/8155) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind) · [Earlier quintic divisor test](https://github.com/vincentkoc/solved-conjectures/pull/537) · [Quadratic index classification](https://github.com/vincentkoc/solved-conjectures/pull/835)

Codex assisted with the formalization.