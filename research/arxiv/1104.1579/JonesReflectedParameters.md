# Two complete Jones polynomial parameters and a sharper fourth-parameter restriction

Put $P_{m,j}(X)=X^j+\cdots+X+m$, for positive $j$. In Jones’s Conjecture 4.1, $t=2\lceil(k+1)/2\rceil+1$, $m=2(2^t+1)/3$, and $j\ge t-k$. The two classifications below hold for every positive degree. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

| Paper parameter | Constant $m$ | Result over $\mathbb Q$ |
| --- | ---: | --- |
| $k=8,9$, so $t=11$ | 1366 | $P_{1366,j}$ is irreducible exactly when $j\ne11$. |
| $k=10,11$, so $t=13$ | 5462 | $P_{5462,j}$ is irreducible exactly when $j\ne13$. |
| $k=6,7$, so $t=9$ | 342 | Reducibility forces $j=9$ or $30\mid j+1$. The degrees $j\equiv9\bmod90$ are classified completely. |

The exceptional polynomial has the rational root $-2$ in all three cases. At $t=9$, the previous obstruction left four entire classes, $9,29,59,89$ modulo 90. The first now contributes only $j=9$. Other degrees with $30\mid j+1$ remain subject to the earlier prime-power and Frobenius restrictions. [Fifth parameter](CunninghamJonesFifthParameter.lean) · [Sixth parameter](CunninghamJonesSixthParameter.lean) · [Fourth-parameter restriction](CunninghamJonesFourthExceptionalClass.lean) · [Earlier degree classes](JonesComplementaryOrders.md)

## Factor constants and reflection

At $t=11,13$, the odd parts $q=(2^t+1)/3$ are the primes 683 and 2731. Any nontrivial monic factorization over the integers then has constant terms 2 and $q$. A constant-two factor forces $j\equiv t\bmod t(t+1)$, in particular $j$ is odd. Writing $P=AB$ with $A(0)=2$, reverse $B$ and put $G=A\,\mathrm{rev}(B)$. Then $G$ has endpoints 2 and $q$, satisfies $G(1)=j+2q$, and has the same product with its reversal as $P$. These are the hypotheses of the notebook’s reflected-coefficient search. [General implication](CunninghamJonesCertifiedParameter.lean) · [Factor constants and orders](CunninghamJonesComplementaryOrders.lean) · [Reflection identities](CunninghamJonesReflectedFactors.lean) · [Related large-gap method of Sawin, Shusterman and Stoll](https://arxiv.org/abs/1803.10811)

At $t=9$, a nontrivial factorization can have other constant terms. In the class $j\equiv9\bmod90$, take the smaller of the two positive constants, $u$. It exceeds one, divides 342, and has $u^2\le342$. The earlier resultant congruence gives $u^{j+1}=1\bmod341$. Every candidate has $u^{90}=1\bmod341$, and only $u=2$ has $u^{10}=1\bmod341$. The same reflection test therefore applies with $q=171$, even though 171 is composite. [Fourth-parameter constant test](CunninghamJonesFourthReflection.lean)

## Finite certificates for all degrees

Write the coefficients of $G$ from both ends until the two lists meet. Once the endpoints have been removed, the sum of the remaining squared deviations from one is
$$
B=(2q-1)^2-1-(q-1)^2.
$$
At each step the product with the reversal fixes the integer $T$ in $qx+2y=T$, where $x,y$ are the next two coefficients. Only pairs with $(x-1)^2+(y-1)^2\le B$ survive. The search subtracts this cost from the remaining budget. A pair of lists meeting in a genuine reflected polynomial must exhaust the budget, have the required total sum, and end at the allowed degree residue. The certificate excludes every such terminal other than the exceptional degree. Reaching the fuel limit with a live unexplored state causes the check to fail. [Child relation and terminal test](CunninghamJonesEndpointSearch.lean) · [Kernel-checked subtree construction](CunninghamJonesReflectionCertificate.lean)

An independent integer enumeration solved the linear equation at each node and applied the square budget directly. States include the initial two endpoints. The depth is the first extension step that yields no state.

| $t$ | $q$ | Initial budget | States | Largest layer | Depth | Degrees meeting the budget and sum |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 171 | 87,380 | 31,021 | 1,516 | 49 | 9 |
| 11 | 683 | 1,398,100 | 46,212 | 1,915 | 58 | 11 |
| 13 | 2731 | 22,369,620 | 59,314 | 2,345 | 56 | 13 |

The three certificates are separate named declarations. Lean checks their integer computations by reduction. The proof generator chooses the subtree sizes. [Parameter 9 certificate](CunninghamJonesNineCertificate.lean) · [Parameter 11 certificate](CunninghamJonesElevenCertificate.lean) · [Parameter 13 certificate](CunninghamJonesThirteenCertificate.lean)

## Scope and replay

The declarations in namespace `CunninghamChain` are `jones_fifth_parameter_irreducible_iff`, `jones_sixth_parameter_irreducible_iff`, and `jones_fourth_reducible_degree`. The pinned DeepMind declarations ask for infinitely many integer seeds of each prescribed exact Cunningham length, including primality throughout the prefix and a nonprime next term. These classifications leave both integer-chain questions and the general polynomial conjecture unresolved. Jones’s 2012 corrigendum gives corrected proofs of the existence of polynomial chains of prescribed length for both signs. The present proof extends the earlier reflected-factor classification at constant 86. [Canonical integer-chain predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones’s corrigendum](https://doi.org/10.1016/j.jnt.2012.02.015) · [Constant 86](JonesThirdParameter.md)

The live DeepMind source matched the pinned blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. A November 29, 2026 search of the DeepMind issues and pull requests, the Left to Solve DeepMind index, and Open Math Agents found the integer-chain declarations and reductions. Searches by the polynomial constants, factor orders and reflection method found no matching classification there. This comparison concerns those indexes. [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Left to Solve index](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. From the notebook with `FC` set to that checkout, run

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFourthExceptionalClass \
  CunninghamJonesFifthParameter CunninghamJonesSixthParameter)
~~~

A clean rebuild and independent kernel replay covered 16 proof modules and one separate audit module. The 50 axiom reports named all nine new public theorems. The three certificate declarations used only `propext` and `Quot.sound`. All reported axioms belonged to `propext`, `Classical.choice` and `Quot.sound`. The 282 compiler-resolved Formal Conjectures sources matched the pinned Git blobs.

Codex assisted with the formalization.
