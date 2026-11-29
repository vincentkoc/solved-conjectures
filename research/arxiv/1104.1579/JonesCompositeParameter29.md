# All positive degrees at Jones's parameter 29

For every positive integer $j$, the polynomial
$$
357913942+X+X^2+\cdots+X^j
$$
is irreducible over $\mathbb Q$ exactly when $j\ne29$. At degree 29 the complete factorization over $\mathbb Q$ consists of $X+2$ and a monic irreducible factor of degree 28. This settles Jones's Conjecture 4.1 for $k=26$ and $k=27$ throughout the prescribed degree ranges. The previous classification at the same parameter covered only powers of 29. The odd part $178956971=59\cdot3033169$ is composite. [All-degree theorem](CunninghamJonesTwentyNineAllDegrees.lean) · [Previous degree tower](JonesPrimeIndexTower.md) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

## Forcing a constant-two factor

Write $m=357913942$ and suppose a nontrivial monic integral factorization has constants $1<u\le v$ with $uv=m$. Since $u\le\sqrt m<3033169$, the prime $3033169$ divides $v$ and $u$ divides $118$. Thus $u\in\{2,59,118\}$. The existing factor congruences give
$$
u^{j+1}\equiv1\pmod{m-1},\qquad (u^2)^j\equiv1\pmod v.
$$
For $u=59$ and $118$, the complements $v$ are $6066338$ and $3033169$. In both cases $7\mid m-1$ and $u^3\equiv-1\bmod7$, forcing $j+1$ even. In the respective complementary moduli $(u^2)^{758292}\equiv-1\bmod v$, forcing $j$ even. These requirements are incompatible. Hence $u=2$. The general implication in `JonesCompositeReflection.classify` takes a proof that these two congruences force $u=2$. This replaces the earlier assumption that the entire odd part is a prime power. [Modular calculation](CunninghamJonesTwentyNineConstants.lean) · [Parity and classification criterion](CunninghamJonesCompositeReflectionCriterion.lean) · [Factor congruences](JonesComplementaryOrders.md)

## Excluding all other degrees

A constant-two factor forces $j\equiv29\bmod870$. Reverse its complementary monic factor and multiply by the first factor. The resulting polynomial has endpoints 2 and 178956971. Its product with its reversal and its value at 1 agree with those of the original polynomial in the manner required by the reflected-factor test. That test determines the next pair of integer coefficients from a linear equation and the remaining sum of squared deviations. At a terminal the coefficients must exhaust the budget, have the required sum and satisfy the degree congruence. Every possible factorization traces a path in this tree. [Reflected-factor argument](JonesReflectedParameters.md) · [Tree and stopping condition](CunninghamJonesEndpointSearch.lean)

An independent enumeration starting with budget $96076792050570580$ visited 265,292 states. The largest level contained 6,742 states and the 104th extension was empty. Before excluding the exceptional degree, only degree 29 met the endpoint, sum and budget conditions. This depth also bounds the number of paired coefficients by 104, whereas the next positive degree allowed by the congruence would be 899. The Lean predicate tests for a terminal of degree different from 29, and the certificate rules out every such terminal at every depth. At each branch the kernel checks the computed child list against the stated list using decidable equality. [Checked child lists](CunninghamJonesCheckedReflection.lean) · [Parameter certificate](CunninghamJonesTwentyNineReflection.lean)

The first degree beyond 29 allowed by the congruence also has a direct finite-field check. At $j=899$, the degrees of the irreducible factors modulo 5 are $7,9,23,137,139,238,346$. Modulo 17 they are $5,7,10,22,25,166,664$, and modulo 19 they are $8,21,164,179,206,321$. No integer from 1 through 449 is a subset sum of all three lists. A monic rational factorization would give an integral factor of such a degree in every reduction. A second computation checked squarefreeness and all 44 Frobenius gcd degrees for divisors of the listed degrees.

## The exceptional cofactor

For every prime $t\ge3$ for which 2 has order $t-1$ modulo $t$, the exceptional polynomial has an integral factorization $(X+2)B$. Modulo 2 the original polynomial becomes $X(1+X+\cdots+X^{t-1})$ and $X+2$ becomes $X$. Thus the monic cofactor reduces to the cyclotomic polynomial $\Phi_t$. Its degree equals the multiplicative order of 2, so it is irreducible over the field of two elements. Monicity and Gauss's lemma give irreducibility over $\mathbb Q$. At $t=29$ the order is 28, verified by the prime divisors 2 and 7 of 28. [Exceptional factorization](CunninghamJonesTwentyNineAllDegrees.lean) · [Finite-field theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Polynomial/Cyclotomic/Factorization.lean)

## Scope and replay

The pinned DeepMind declarations quantify over prime natural seeds of each prescribed exact first- or second-kind integer chain length. The all-degree result concerns the polynomial question from the paper. Those two integer infinitude questions remain open. Jones’s corrigendum gives corrected existence proofs for polynomial chains of prescribed length. [Corrigendum](https://doi.org/10.1016/j.jnt.2012.02.015) · [Pinned integer predicates and hypotheses](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt the 13 proof modules and one named axiom audit. The independent Lean kernel replayed all 14 modules. All 48 axiom reports, including the seven contributions named in the audit, use only `propext`, `Classical.choice` and `Quot.sound`. The reflected certificate itself uses only `propext` and `Quot.sound`. All 282 recursively compiler-resolved Formal Conjectures sources, including the umbrella modules, matched the pinned Git blobs.

The live and pinned DeepMind integer-chain files shared blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Searches of open and closed DeepMind and Open Math Agents issues and PRs checked the polynomial, its exceptional cofactor and the reflected-degree test. The Left to Solve DeepMind index returned three related integer-chain reductions among 23,935 records. The personal notebook’s earlier parameter-29 result treats prime-index degree towers. [DeepMind source PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Earlier tower result](https://github.com/vincentkoc/solved-conjectures/pull/719)

A separate coefficient recurrence multiplied out the integral quotient at all 53 odd prime parameters through 251. Binary polynomial arithmetic tested each reduction using successive Frobenius powers and polynomial gcds. Exactly 24 reductions were irreducible, agreeing with the primitive-root test at every parameter.

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesTwentyNineAllDegrees)
```

Codex assisted with the formalization.
