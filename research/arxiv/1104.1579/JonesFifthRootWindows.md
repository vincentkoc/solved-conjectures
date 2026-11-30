# Jones prime-power degrees in every sub-fifth-root window

For odd $t\ge3$, put $m_t=2(2^t+1)/3$ and $P_{t,j}(x)=m_t+x+\cdots+x^j$. Let $T(X)$ be a nonnegative integer with $T(X)/X^{1/5}\to0$. A proportion tending to one of primes $q\le X$ satisfies
$$
P_{t,q^n}\text{ is irreducible over }\mathbb Q
\qquad(3\le t\le T(X),\quad t\text{ odd},\quad n\ge0).
$$
This holds at every sufficiently large sample size with every parameter included. For instance it covers $T(X)=\lfloor X^{1/5}/\log\log X\rfloor$ and every fixed power $X^\alpha$ with $0\le\alpha<1/5$. [Density and prime-power specializations](CunninghamJonesFullParameterWindows.lean) · [Previous one-seventh window](GrowingJonesPrimePowerDegrees.md)

Let $E(T,X)$ be the set of exceptional prime bases, and put $w(S)=\sum_{q\in S}(1+\lfloor\log_2 q\rfloor)$. For $X\ge1$ and $T^3\le X^2$ the unconditional estimate is
$$
w(E(T,X))\le4T(T+1)+608X^{6/7}T^{5/7}.
$$
In particular, writing $D=X^{1/5}$, eventually in $X$ and simultaneously for every integer $T\le D$,
$$
\frac{|E(T,X)|}{\pi(X)}\le
\frac{\sqrt X+1}{\pi(X)}+\frac{32}{D}+2432(T/D)^{5/7}.
$$
The last term vanishes for the stated sub-fifth-root windows. At a fixed positive fraction of the endpoint the formula gives a quantitative upper bound. [Weighted prime count](CunninghamJonesExceptionalPrimeWeight.lean) · [Prime-count conversion](CunninghamJonesPrimeWeightTail.lean) · [Normalized estimate](CunninghamJonesFifthRootWindows.lean)

## Choosing the order tests

A regular prime base divides neither $m$ nor $\varphi(m)$. A reducible polynomial at such a base forces $m=u(u+1)$. For $m>6$ with $m\equiv2\pmod4$, write $w$ for the even member of this pair and $v$ for the odd one. Choose one odd prime $a\mid w/2$ and one prime $b\mid v$. The same two choices work for every base and every exponent. The case $m=6$ has no regular exceptional base. [Consecutive constants](CunninghamJonesConsecutiveConstants.lean) · [Choice of a single pair](CunninghamJonesSplitWitness.lean) · [Regular rows](CunninghamJonesRegularBaseRows.lean)

At a regular prime $q$, test the grid $2^i a^k$ for $0\le i\le R$, $0\le k\le S$, and test the powers $b^h$ through $H$. If the two-generator subgroup is too small, a collision yields a prime divisor of $2^i a^k-1$ or $|2^i-a^k|$ with a nonzero exponent pair. Otherwise its order is at least $(R+1)(S+1)$. If also $\operatorname{ord}_q(b)>H$ and $q\le(R+1)(S+1)H$, coprime orders would have a product exceeding $q-1$. The common order factor supplies the obstruction to polynomial factorization. Keeping the exponent bound on $2$ distinct from the bound on $a$ charges only $i+k\log_2 a$ bits per relation. This uses the short-relation argument in Gupta–Murty's subgroup lemma. [Original lemma](https://mrammurty-ai.github.io/gupta-murty.pdf#page=2) · [Rectangular grid](CunninghamJonesOrderGrid.lean) · [Bit estimates](CunninghamJonesRectangleWeights.lean)

For $m\le2^L$ the two order tests have total bit weight at most
$$
2LH^2+4(R+1)(S+1)(R+LS).
$$
Taking ceilings of $R_0=X^{2/7}L^{4/7}$, $S_0=X^{2/7}L^{-3/7}$ and $H_0=X^{3/7}L^{-1/7}$ gives a bound of $152X^{6/7}L^{5/7}$ when $L\ge1$ and $L^3\le X^2$. Distinct exceptional parameters satisfy $2t<t'$ when $t<t'$. Their total $5/7$-power weight through $T$ is at most $4T^{5/7}$. The remaining primes divide $m_t\varphi(m_t)$ at some parameter and cost at most $4T(T+1)$ bits. [Balanced tests](CunninghamJonesBalancedOrderTests.lean) · [Fractional parameter sum](CunninghamJonesFractionalParameterMass.lean)

Jones's Conjecture 4.1 concerns prescribed degrees of a polynomial chain. DeepMind's two canonical predicates ask for infinitely many integer prime seeds at each fixed exact chain length. These questions remain open. The density theorem here controls prime-power polynomial degrees in the stated growing parameter window. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned DeepMind declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

An independent integer calculation checked the rounded grid budgets at all 8,847 positive pairs $X\le320$, $L^3\le X^2$. A separate check of 10,708 split, prime-base and rectangle choices, with $3\le u\le50$ and $q\le640$, found all 20 coprime-order obstructions in the predicted sets.

## Replay

Lean 4.33.1 rebuilt and independently kernel-replayed 138 notebook modules. The audit covered 51 named declarations. All 520 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound` and 7 reports were axiom-free. All 282 recursively compiler-resolved Formal Conjectures sources, including the umbrella imports, matched the pinned commit.

The live DeepMind chain declarations matched the pinned source. The 26,811 Left to Solve records included three reductions of the integer-chain conjectures. DeepMind and Open Math Agents issue and PR searches also found existing integer-chain work. The earlier all-parameter theorem covered fixed powers below one seventh. A separate sub-square-root theorem permits a common exceptional parameter, and removes it on a density-one set of scale indices. The theorem here includes every parameter at every sufficiently large sample size throughout any sub-fifth-root window. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Earlier all-parameter theorem](https://github.com/vincentkoc/solved-conjectures/pull/889) · [One-omission theorem](https://github.com/vincentkoc/solved-conjectures/pull/898)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFullParameterWindows)
~~~

Codex assisted with the formalization.
