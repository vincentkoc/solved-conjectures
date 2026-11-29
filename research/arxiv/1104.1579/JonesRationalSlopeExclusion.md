# Rational slopes and bounded-degree factors of Jones polynomials

Put $m_t=2(2^t+1)/3$ for odd $t\ge3$ and $P_{t,j}=m_t+X+\cdots+X^j$. Let $E_D(t)$ consist of every positive $j$ for which $P_{t,j}$ has a nonconstant monic rational divisor of degree at most $D$. This includes the entire polynomial if $j\le D$. For $D\ge1$ and $n=\lfloor\log_2 t\rfloor$ the unconditional count is
$$
n\,|E_D(t)|\le16Dt \qquad (n\ge8D+8).
$$
For each $B\ge1$, at most $D(3D+2)2^{(B+1)D}$ such indices satisfy $Bj\ge t$, independently of $t$. Both estimates allow arbitrary odd parts of $m_t$. [All-degree count](CunninghamJonesSmallFactorDensity.lean) · [Proportional range and finite set](CunninghamJonesSmallFactorCounts.lean)

Every positive rational slope has a fixed proportional neighborhood where bounded-degree factors are eventually excluded, with one exception. For positive integers $a,b,D$ there exist $K,T>0$ such that, if $t\ge T$ is odd, $K|aj-bt|\le j$, and $P_{t,j}$ has a monic rational divisor $F$ of degree between $1$ and $D$, then $a=b$, $j=t$ and $F=X+2$. This linear factor occurs at $j=t$. Thus along any sequence with $t\to\infty$ and $j/t$ tending to a positive rational, a bounded-degree divisor off the prescribed exception is eventually impossible. [Uniform rational neighborhoods](CunninghamJonesUniformSlopeExclusion.lean) · [Rational root at the prescribed degree](CunninghamJonesLinearFactors.lean)

## Locating the exceptional degrees

Gauss's lemma lifts a monic rational divisor to a monic integral divisor $A$ of the same degree $d$. Its constant $c>1$ divides $m_t$. Two estimates control consecutive powers of $c$.
$$
2^{(t-2)d}\le c^{j+1},\qquad c^j\le2^{(t+1)d}.
$$
The bound at one gives $(m_t-1)^d|A(1)|\le2^d c^{j+1}$, and $A(1)$ is a nonzero integer since $P_{t,j}(1)>0$. Every root $z$ also satisfies $|z|>1$ and $z^{j+1}=m_t-(m_t-1)z$, so $|z|^j\le2m_t$. Multiplication over the roots of $A$ gives the second bound. [Constant estimates](CunninghamJonesSlopeConstantBounds.lean) · [Distance estimate at one](CunninghamJonesFactorAtOne.lean) · [Gauss lift](CunninghamJonesRationalSlopeBands.lean)

For each $d,c$, put $L=\lfloor\log_c(2^{(t+1)d})\rfloor$. Every compatible index satisfies $j\le L\le j+3d+1$. This leaves at most $3d+2$ integers. If $Bj\ge t$ then $c\le2^{(B+1)d}$, giving the proportional bound by counting pairs $(c,d)$. The complementary range contains at most $\lfloor t/B\rfloor$ indices. Taking $B=\lfloor n/(4D)\rfloor$ yields the logarithmic saving. [Degree windows](CunninghamJonesSmallFactorWindows.lean) · [Counting argument](CunninghamJonesSmallFactorCounts.lean)

## Rational slopes

Set $h=|aj-bt|$ and $K_0=2^{ad}$. For $0<x<y$ with $x\le K_0$, Bernoulli's inequality gives $2x^{K_0}\le y^{K_0}$. Repeating this in complete blocks in the two constant estimates forces the integer equality $c^b=2^{ad}$ whenever
$$
2^{ad}\big((h+a+2b)d+1\big)\le j.
$$
Then $c$ is a power of two, while $m_t$ contains exactly one factor of two. Hence $c=2$. The constant-two index congruence gives $j\equiv t\bmod t(t+1)$, forcing $j=t$ if $j<t(t+1)$. For $t\ge7$, the degree ceiling $(t-2)d\le t+1$ forces $d=1$. Thus $A=X+2$ and $a=b$. Choosing $K=2D\,2^{aD}$ gives the proportional neighborhood. [Integer rounding](CunninghamJonesSlopeRounding.lean) · [Rational band](CunninghamJonesRationalSlopeBands.lean) · [Constant-two index class](CunninghamJonesComplementaryOrders.lean) · [Degree ceiling](CunninghamJonesFactorDegreeCeiling.lean)

## Scope and verification

Jones's Conjecture 4.1 asks for full irreducibility at every nonexceptional degree in its range. Factorizations with every factor of growing degree remain possible under these estimates. The pinned DeepMind declarations ask for infinitely many exact first- and second-kind chains of natural primes. Both remain open. The notebook's earlier bounded-degree theorem for the common linear seed $a(X-1)$ concerns the iterates $T_{n+1}=XT_n\pm1$. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer-chain declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Common linear seed](BoundedDegreeChains.md)

An independent calculation enumerated every possible monic integer divisor of degrees one through three for the 1,947 pairs with odd $7\le t\le71$ and $\lceil(t+1)/2\rceil\le j\le2t$. The root bound gives $|z|\le4$ throughout. Viète's formulas and $c\mid m_t$ give a finite coefficient box. The calculation screened 236,374 candidates summed across the parameters modulo 65,521, then tested surviving divisibility over the integers. The only factors found were the 33 prescribed linear factors. All passed the degree-window inequalities. Across five rational slopes, 32 of these hits met an explicit rounding threshold.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 14 proof modules and a separate named-audit module from frozen sources. All 15 modules passed independent kernel replay. The 51 axiom reports covered all 11 new theorems and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures source files, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The pinned and live DeepMind Cunningham source shared blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The two declarations prescribe exact lengths for integer prime chains. Searches of open and closed DeepMind and Open Math Agents issues and PRs found the statement work and no matching density or slope-exclusion result. The prior personal theorem adds square coefficients to eventual irreducibility for the distinct common linear seed $a(X-1)$. The Left to Solve DeepMind index returned three Cunningham entries among 24,094 records, all on the integer predicates. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Source PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Square-coefficient theorem](https://github.com/vincentkoc/solved-conjectures/pull/379) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesUniformSlopeExclusion)
~~~

Codex assisted with the formalization.
