# Multiplicative order obstructions for Jones factor constants

For $P_{m,j}=X^j+\cdots+X+m$, $m\ge2$ and $j\ge1$, form a graph on the distinct prime divisors of $m$. Join different vertices $p,s$ if neither divides $j$ and there is an integer $k\nmid j$ such that, for **each** prime $q\mid j$, both $\operatorname{ord}_q(p)$ and $\operatorname{ord}_q(s)$ are divisible by $k$. Each edge can use its own $k$.

**If the graph is connected, $P_{m,j}$ is irreducible over $\mathbb Q$.** More precisely, in every monic integral factorization $P_{m,j}=AB$, the primes dividing $A(0)$ form a union of whole connected components. This replaces the previous sufficient condition that one common divisor work for every coefficient prime and every degree prime. [Order graph and component theorem](CunninghamJonesOrderConnectivity.lean) · [Earlier common-order theorem](CunninghamJonesCommonOrder.lean)

The coefficient of $X$ is one, so the two factor constants are coprime. Both nonconstant monic factors have absolute constant term greater than one. If $p\mid A(0)$ and $s\mid B(0)$, reduction modulo $p$ forces $k\mid\deg B$ and reduction modulo $s$ forces $k\mid\deg A$. Their degrees sum to $j$, contradicting $k\nmid j$. Propagating the divisibility of one factor constant along a path proves the component statement. [Factor constants and cut criterion](CunninghamJonesOrderCuts.lean) · [Finite-field degree theorem](CunninghamJonesOrderDegrees.lean)

## Mixed degrees

For every $m\ge2$ divisible by two and supported on $\{2,3,19\}$, $P_{m,j}$ is irreducible whenever all prime divisors of $j$ belong to $\{53,521,547,677\}$. In particular this applies to Jones's fourth constant $342$. The orders below give $k=2$ on the edge from 2 to 3 and $k=13$ on the edge from 2 to 19 whenever those coefficient primes occur. Positive degree one is included.

| $q$ | $\operatorname{ord}_q(2)$ | $\operatorname{ord}_q(3)$ | $\operatorname{ord}_q(19)$ |
| ---: | ---: | ---: | ---: |
| 53 | 52 | 52 | 52 |
| 521 | 260 | 520 | 520 |
| 547 | 546 | 14 | 273 |
| 677 | 676 | 676 | 676 |

At $m=342$, $j=547\cdot677=370319$, any common order divisor for all the pairs divides $\gcd(14,273,676)=1$. The graph criterion still certifies irreducibility. The Lean proof checks the power residues needed for the two edges and separately certifies the failure of the earlier hypothesis. [Modular certificates](CunninghamJonesMixedOrderData.lean) · [Mixed-degree family](CunninghamJonesMixedOrderDegrees.lean)

## One edge can suffice for the fourth constant

For $m=u(u+1)$, $u>1$, and $\gcd(j,\varphi(m))=1$, a reducible polynomial would have factors with constants $u$ and $u+1$. One order edge between the prime supports of these two integers rules this out. At $m=342=18\cdot19$, an edge from either 2 or 3 to 19 itself forces $j$ coprime to $\varphi(342)=108$. Indeed, 19 is one modulo both 2 and 3. If either divided $j$, the necessary common order divisor on that edge would divide one. [Fixed consecutive split](CunninghamJonesConsecutiveConstants.lean) · [Single-edge criterion](CunninghamJonesConsecutiveOrderLink.lean)

Every positive divisor of $(89\cdot331)^n$, for every $n\ge0$, is therefore an irreducible degree at $m=342$. Both 3 and 19 have order divisible by 11 modulo 89 and 331. At $j=89\cdot331=29459$, the coefficient prime 2 is isolated since $2^{11}=1\bmod89$ and $2^{30}=1\bmod331$. Thus the full graph really can be disconnected. Both explicit mixed examples have degree $-1\bmod30$, the class left by the earlier fourth-parameter restriction. [Disconnected graph and irreducibility](CunninghamJonesSeparatedDegrees.lean) · [Earlier fourth-parameter restriction](JonesReflectedParameters.md)

A bounded run of the earlier reflected-coefficient search at endpoints 18 and 19 had layer sizes 1, 26, 219, 2,117, and 14,593. The fifth extension already exceeded 45,000 states when the run was stopped. The order proof above does not depend on completing that tree.

## Scope and replay

Jones's Conjecture 4.1 asks for the unique reducible degree in a specific family of positive-coefficient polynomials. The results above give sufficient criteria and families inside its fourth parameter. The general fourth-parameter classification and the canonical infinitude statements for integer prime Cunningham chains remain unresolved here. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical exact-length predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesMixedOrderDegrees CunninghamJonesSeparatedDegrees)
~~~

A fresh build and independent kernel replay covered 14 proof modules and a separate audit naming all 15 new public theorems. All 63 axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. The 282 compiler-resolved Formal Conjectures blobs matched the pin. Independent modular exponentiation reproduced the displayed order table and the isolated vertex at degree 29459.

The live DeepMind statement matched blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3` on November 29, 2026. The source issue and two PRs concern integer chain lengths. A search of 22,481 Left to Solve records returned three reductions of the integer statements. Searches of Open Math Agents and the personal notebook found the earlier common-order result and no matching graph or single-edge theorem. [Canonical issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Parallel formalization](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Common-order result](https://github.com/vincentkoc/solved-conjectures/pull/305) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
