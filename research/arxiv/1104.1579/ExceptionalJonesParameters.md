# Exceptional parameters in Jones’s polynomial family

Put $m_t=2(2^t+1)/3$ for odd $t\ge3$ and $P_{m,j}=m+X+\cdots+X^j$. Call $t$ exceptional if **some** positive $j$ coprime to $\varphi(m_t)$ makes $P_{m_t,j}$ reducible over $\mathbb Q$. Two exceptional parameters $t<t'$ satisfy $t'>2t$. Consequently at most $1+\lfloor\log_2N\rfloor$ parameters through $N\ge1$ are exceptional. This density-zero set of parameters covers all positive coprime degrees simultaneously. [Unconditional gap, count and density](CunninghamJonesParameterLacunarity.lean)

## The gap

Reducibility forces the constant to have the form $m_t=u(u+1)$ with $u>1$. Let $v=2u+1$ and $h=(t+3)/2$. Substitution gives $3v^2=2^{2h}+11$. For a second solution with $h'>h$ and odd coordinate $w$, write $A=2^h$ and $s=2^{h'-h}$. Then

$$
3(sv-w)(sv+w)=11(s^2-1).
$$

The integer $sv-w$ is positive. Also $2v>A$ and $2w>sA$, so $sv+w>sA$. If $A\ge4s$, the left side would exceed $12s^2$. Thus $A<4s$, giving $h'\ge2h-1$ and hence $t'\ge2t+1$. The map $t\mapsto\lfloor\log_2t\rfloor$ is therefore injective on the exceptional set. [Consecutive-constant theorem](CunninghamJonesConsecutiveConstants.lean) · [Gap proof](CunninghamJonesParameterLacunarity.lean)

## Reduction to an integral-point table

Multiplying the norm equation by three and taking $x=3v$ gives $x^2-33=3\cdot2^{t+3}$. Here $x$ is a positive odd multiple of three. Rafael von Känel and Benjamin Matschke tabulated the nonnegative $\{2,3\}$-integers $x$ for which $x^2+b$ is a $\{2,3\}$-unit. Filtering the row $b=-33$ for odd integral multiples of three with positive right side gives $x=9,15,111$. These yield $t=1,3,9$, respectively. Jones’s range starts at three. [Authors’ table description](https://bmatschke.github.io/solving-classical-diophantine-equations/) · [Immutable data row](https://github.com/bmatschke/solving-classical-diophantine-equations/blob/97034f286c52b8e64f82bf00816a561aa01e26cd/generalized-ramanujan-nagell-equations/ramanujanNagellXY__maxB1000_c1_n2.txt#L5793-L5810)

The Lean corollary takes completeness of this filtered row as the explicit hypothesis `TableMinus33`. It narrows all reducible coprime-degree pairs to the known cubic $(t,j)=(3,3)$ or the finite range

$$
t=9,\qquad 30\mid j+1,\qquad 59\le j,\qquad j+1\le4^{233249}.
$$

At $t=9$ the constant is $342=18\cdot19$. The necessary congruence $18^{j+1}=1\bmod341$ forces $30\mid j+1$, since 18 has order 30 modulo 341. The earlier small-degree theorem rules out $j=29$, and the fixed-coefficient theorem supplies the upper endpoint. Whether this remaining range contains a reducible coprime degree is unresolved here. The gap and count above use no table. [Table hypothesis and corollary](CunninghamJonesRamanujanNagell.lean) · [Small-degree classification](JonesLucasCoefficientBound.md) · [Fixed-coefficient cutoff](JonesLargeDegree.md)

## Source and replay

Jones’s Conjecture 4.1 prescribes $t=2\lceil(k+1)/2\rceil+1$ and asks for reducibility precisely at $j=t$ among $j\ge t-k$. The coprimality condition restricts the degrees treated here. DeepMind’s pinned declarations ask for infinitely many prime seeds of each exact positive integer chain length under $p\mapsto2p\pm1$. The full polynomial conjecture and both integer infinitude questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

The live Cunningham source shared the pinned Git blob. DeepMind’s issue and merged PRs record the integer questions. Searches of Open Math Agents and 16,131 Left to Solve entries located related smooth-neighbour work and integer-chain reductions. The earlier notebook result treats fixed degree across all coefficients. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Related OMA contribution](https://github.com/lefttosolve2/open-math-agents/pull/29825) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier notebook proof](https://github.com/vincentkoc/solved-conjectures/pull/542)

The three integral values were extracted with exact rational arithmetic from the pinned data file, SHA-256 `008cae5334b019be01b9bdb95a63df4cb8252f24c9fc327f1cb228383893b65c`. For the Lean replay, set `FC` to the pinned Formal Conjectures checkout and run the following from the notebook root. [Replay environment](../../README.md#replay)

Lean 4.33.1 rebuilt and independently kernel-replayed all 22 notebook modules. All 283 transitive Formal Conjectures source files matched the pin. The seven theorem audits in the two new modules used only `propext`, `Classical.choice` and `Quot.sound`.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesRamanujanNagell)
```

Codex assisted with the formalization.
