# Rational rank and cubic Jones coefficients

Let $E$ be the curve $y^2=x^3+6x-11$ and $P=(2,3)$. For odd $t>3$, any solution of
$$
u(u^2-u+1)=2(2^t+1)/3,\qquad u\ge2,
$$
gives a point $Q=(3u-1,3\cdot2^{(t+1)/2})$ such that $P,Q$ are linearly independent over the integers. In particular, any such parameter forces $\operatorname{rank} E(\mathbb Q)\ge2$. Assuming only that the rank is at most one, the unique parameter for odd $t\ge3$ is $t=3$, witnessed by $u=2$. The previous unrestricted classification required every rational point to be an integer multiple of $P$. [Independent points](CunninghamJonesCubicIndependentPoints.lean) · [Rank and the parameter equation](CunninghamJonesCubicRank.lean) · [Previous classification](DyadicCubicParameterClassification.md)

Cremona's published record for 3672l1 lists rank one and generator $(2:3:1)$. Lean proves that $P$ has infinite order and the rank is at least one. The rank upper bound is external to the Lean theorem. The implication from a later parameter to rank at least two is unconditional and does not use the database. [Cremona's curve data, line 22255](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.00000-09999#L22255) · [Data format](https://johncremona.github.io/ecdata/)

## An independent pair from the ordinate

More generally, take any rational point $Q=(a/c,8b/c)$ on $E$ with $a,b,c$ integers and $c$ odd. Every odd multiple of $Q$ has the same property. Indeed, the curve equation makes $a$ odd, and the tangent formula expresses $2Q$ as $(A/(8s)^2,B/(8s)^3)$ with $A$ odd and $s\ne0$. Translating a point with the ordinate condition by a point of the latter form preserves the condition. In the chord calculation the new common denominator is $c(Ac-(8s)^2a)^3$, which is odd. The ordinate numerator is divisible by eight. [Chord calculation](CunninghamJonesCubicOddChord.lean) · [Duplication and translation](CunninghamJonesCubicOddMultiples.lean)

Suppose $mP+nQ=0$. If $n$ is odd, then $nQ$ satisfies the ordinate condition, while no multiple of $P$ does. If $n$ is even and $m$ is odd, then $P$ has a rational half. The duplication formula would make its abscissa a root of the monic polynomial $X^4-8X^3-12X^2+40X+124$. A rational root would be integral, but this polynomial has no root modulo 16. Finally, when $m,n$ are both even we can halve the relation, since $E(\mathbb Q)$ has no nonzero point of order two. Such a point would give an integer root of $X^3+6X-11$, which has no root modulo 5. Descent on $|m|+|n|$ proves independence. [Halving and rational two-torsion](CunninghamJonesCubicTwoDescent.lean) · [Multiples of $P$](CunninghamJonesCubicOrbit.lean) · [Descent](CunninghamJonesCubicIndependentPoints.lean)

Over the 2-adic integers, every even ordinate $2b$ has exactly one abscissa $x$. Reduction modulo two forces $x$ to be odd. For $f(X)=X^3+6X-11-(2b)^2$, the value $f(1)=-4(1+b^2)$ is even and $f'(1)=9$ is a 2-adic unit. Hensel's lemma gives the point, including one for every ordinate $3\cdot 2^{(t+1)/2}$ in the parameter equation. The independence argument supplies a global restriction despite this local solubility. [Local solubility](CunninghamJonesTwoAdicOrdinates.lean)

## Consequences for Jones's polynomial

Write $m_t=2(2^t+1)/3$ and $P_{m,j}=m+X+\cdots+X^j$. A witness at cutoff $B$ is a positive degree $j$ with $P_{m_t,j}$ reducible over $\mathbb Q$, $\gcd(j+1,\lambda(m_t-1))=4$, and $\gcd(j,\lambda(m_t))\le B$, where $\lambda$ is the Carmichael function. For odd $t>3$, such a witness forces rank at least two whenever $B\le10$ or $t>(B+1)(2B-1)$. If the rank is at most one, a witness exists for $B\le10$ exactly when $t=3$ and $B>0$. For arbitrary $B$, under the same rank hypothesis, the only pair admitting a witness that violates the parameter bound has $(t,B)=(3,1)$. The earlier finite-range classification $t<2^{20}$ is unconditional. [Polynomial consequences](CunninghamJonesDyadicRankExceptions.lean) · [Finite range](CunninghamJonesCubicWindows.lean)

Jones's polynomial Conjecture 4.1 asks which degrees are reducible. DeepMind's two pinned declarations instead quantify over prime seeds generating chains of each prescribed positive exact length, with a nonprime next term. The results above concern Jones's shifted-gcd-four polynomial witnesses. Both prime-chain infinitude questions remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765)

## Replay

From the notebook root, use the pinned Formal Conjectures checkout and Lean 4.33.1.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesDyadicRankExceptions CunninghamJonesTwoAdicOrdinates)
```

Lean 4.33.1 independently rebuilt and kernel-replayed 36 notebook modules. All 282 transitive Formal Conjectures sources matched the pin. All 16 named axiom reports in the seven proof files used only `propext`, `Classical.choice` and `Quot.sound`. Separate exact rational arithmetic checked the first 64 positive and negative multiples of $P$, the two finite root obstructions and the lift with ordinate eight through precision $2^{128}$.

Codex assisted with this formalization.
