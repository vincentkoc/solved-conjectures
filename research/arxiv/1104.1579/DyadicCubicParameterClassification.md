# Cubic coefficients among Jones's dyadic parameters

For odd $t\ge3$, put $m_t=2(2^t+1)/3$. The equation
$$
u(u^2-u+1)=m_t,\qquad u\ge2,
$$
has only the parameter $t=3$ throughout $3\le t<2^{20}$. It gives $u=2$ and $m_3=6$. The finite-range proof uses integer arithmetic alone. For unrestricted $t$, the same conclusion follows in Lean from the published generator of the rational elliptic curve 3672.c1. Completeness of that generator is an explicit input to the unrestricted theorem. [Finite theorem](CunninghamJonesCubicWindows.lean) · [Generator theorem](CunninghamJonesCubicGenerator.lean) · [Cremona generator record, line 22255](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens/allgens.00000-09999#L22255)

## Polynomial consequences

Let $P_{m,j}=m+X+\cdots+X^j$ and let $\lambda$ be the Carmichael function. For a cutoff $B\ge0$, count $t$ if some positive $j$ makes $P_{m_t,j}$ reducible over $\mathbb Q$ and satisfies both
$$
\gcd(j+1,\lambda(m_t-1))=4,\qquad
\gcd(j,\lambda(m_t))\le B.
$$
The same degree must satisfy all three requirements. Through $B=10$ such a degree exists exactly when $t=3$ and $B\ge1$. For arbitrary $B$, the only pair admitting such a degree while violating $t\le(B+1)(2B-1)$ is $(t,B)=(3,1)$. Its witness is $j=3$, since $P_{6,3}=(X+2)(X^2-X+3)$. Both conclusions hold unconditionally for $t<2^{20}$ and for all odd $t\ge3$ on the stated generator input. The earlier estimate allowed logarithmically many exceptional parameters. [Exact cutoff and exception theorems](CunninghamJonesDyadicOrderExceptions.lean) · [Earlier order bound](EffectiveShiftedFourOrders.md)

## The two proofs

A cubic coefficient supplies an integer $x=3u-1\ge5$ with $x^3+6x=9\cdot 2^{t+1}+11$. Hence $y=3\cdot2^{(t+1)/2}$ gives a point on $E:y^2=x^3+6x-11$. If $t>3$, then $8\mid y$. Cremona's row for 3672l1 gives $P=(2,3)$ as a generator and trivial rational torsion. Its independently listed integral points have $x$-coordinates $2,5,18$. The argument below uses the generator record alone. [Coordinate equation](CunninghamJonesDyadicCubicParameters.lean) · [Curve 3672.c1](https://www.lmfdb.org/EllipticCurve/Q/3672/c/1) · [Integral-point table, line 22255](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts/intpts.00000-09999#L22255) · [Cremona's data description](https://johncremona.github.io/ecdata/)

On the rational curve, consider points of the form $(a/c,8b/c)$ with integers $a,b,c$ and odd $c$. Translating such a point by either sign of $4P=(89/64,-93/512)$ preserves this condition. The chord formulas have common denominator $c(89c-64a)^3$, which is odd, and the second numerator is a multiple of eight. Thus the condition on $nP$ depends only on $n\bmod4$. The four representatives are the point at infinity, $(2,3)$, $(5,-12)$ and $(18,77)$. None passes. Lean proves this for the whole cyclic subgroup without any database input. [Curve addition](CunninghamJonesCubicCurve.lean) · [Cleared chord denominators](CunninghamJonesCubicChord.lean) · [Integer multiples](CunninghamJonesCubicOrbit.lean)

For the finite-range proof, an odd root $r$ of $r^3+6r\equiv11\bmod2^e$ is unique modulo $2^e$. Indeed the factor $x^2+xr+r^2+6$ in the difference of the cubics is odd. If $e\le t+1$, the least such residue bounds $x$ from below. An interval is excluded as soon as $r^3>9\cdot2^{t+1}+11$. Starting with $r=53\bmod64$ covers the first candidates. Seventeen subsequent intervals use $e=8,16,\ldots,524288$ and $e\le t+1\le2e$. Newton iteration supplies the candidate residues. Lean checks the congruence, range and inequality at each precision by kernel computation. [Uniqueness and interval criterion](CunninghamJonesCubicResidue.lean) · [Certificates](CunninghamJonesCubicWindows.lean)

There is also an unconditional spacing bound without an upper cutoff. If $t<t'$ both give cubic coefficients, their coordinates are congruent modulo $2^{t+1}$ and both are $2\bmod3$. The larger coordinate exceeds the smaller by at least $3\cdot2^{t+1}$. Cubing gives **$t'\ge3t+4$** for every such pair. [Spacing theorem](CunninghamJonesCubicSpacing.lean)

## Scope and replay

Jones's Conjecture 4.1 predicts a single reducible degree $j=t$ in his prescribed polynomial family. The shifted-gcd-four condition restricts the results above. The two pinned DeepMind declarations ask for infinitely many prime seeds of each positive exact chain length for the two chain recurrences. Both chain questions and the full polynomial conjecture remain open here. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical predicates and conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4765)

From the notebook root, use the pinned Formal Conjectures checkout and Lean 4.33.1.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesDyadicOrderExceptions CunninghamJonesCubicSpacing)
```

Lean 4.33.1 independently rebuilt and kernel-replayed all 30 notebook modules in these two dependency closures. All 282 transitive Formal Conjectures sources matched the pinned revision. The 17 named axiom reports in the nine proof files used only `propext`, `Classical.choice` and `Quot.sound`. A separate integer computation checked each of the 17 doubling intervals.

Codex assisted with this formalization.
