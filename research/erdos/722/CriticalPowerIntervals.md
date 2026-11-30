# Linear intervals of disjoint Steiner copies

Fix a rank $r\ge 1$. For every sufficiently large $v$, take any Steiner system $D=S(r,2r,v)$. There is a single cycle $f$ through all $v$ points such that
\[
D,\ fD,\ f^2D,\ldots,\ f^{\lfloor v/(C_r+1)\rfloor}D
\]
have pairwise disjoint block families. The count includes the prescribed system itself. All powers preserve the canonical design predicate. At rank two the existence spectrum for this packing, for all sufficiently large $v$, is exactly $v\equiv 1,4\pmod {12}$. At rank three the construction applies unconditionally to every $S(3,6,5^d+1)$ for all sufficiently large $d$, and such designs exist. [Canonical theorem and both families](Erdos722CanonicalPowerIntervals.lean) · [Hanani’s four-point construction](../Erdos722HananiFour.lean) · [Six-point sublines](../Erdos722ProjectiveSublines.lean)

## Prescribed permutations

Let $D$ be any family of $2r$-subsets of a $v$-point set in which distinct blocks meet in fewer than $r$ points. One may prescribe an entire list $S$ of fixed-point-free permutations, of arbitrary cycle types. A common labelling $g$ makes $s(gD)$ block-disjoint from $gD$ for every $s\in S$ whenever $C_r|S|\le v$ and $v\ge\max(8r,3E_r)$. The proof gives explicit constants
\[
E_r=2^{4r}(4r)!,\quad B_r=r+1+2^{2r+1},\quad
C_r=32r(r+1)B_r E_r.
\]
Taking the first positive powers of any full cycle supplies the directions. Differences of two exponents in the interval lie on the same list. Conjugating the full cycle by the common labelling puts the original system at exponent zero. [Prescribed directions](Erdos722CriticalDirectionAvoidance.lean) · [Full cycle and powers](Erdos722LinearCyclicSubpackings.lean)

## Why a linear list fits

Suppose two distinct blocks $A,B$ collide under a prescribed permutation $s$ after relabelling. Put $t=|A\cap B|<r$. Then the image of their union agrees with $U\cup sU$ for a $2r$-set $U$ satisfying $|U\cap sU|=t$. Forbidding this one equality of supports suffices. On the source side, intersecting a block in $t$ points costs a factor of order $v^{-t}$. Requiring a source support to contain a specified point reduces its exponent by one more. On the target side that point must belong to $U$ or its inverse image under $s$ must belong to $U$. [Source counts](Erdos722CriticalBlockPairRows.lean) · [Target counts](Erdos722PermutationUnionTargets.lean)

A block carried to itself gives a separate row of forbidden images. Every stable $2r$-set meets at most $r$ orbits because $s$ has no fixed points. Its orbit labels determine it, and a required point fixes one of the labels. These two counts hold for every cycle type. Dividing either point incidence product by the number of possible images of its support gives a bound of order $|S|/v$. The finite local lemma for permutations now gives one common avoiding labelling. [Stable sets with a specified point](Erdos722PointedInvariantCensus.lean) · [Incidence bounds](Erdos722CriticalDirectionIncidences.lean) · [Permutation row charges](Erdos722CriticalDirectionCharges.lean) · [Lu and Székely on random injections](https://people.math.sc.edu/lu/papers/randinj.pdf)

## Scope

The generic theorem takes a prescribed partial packing as input. The canonical theorem takes the exact pinned predicate $\mathrm{IsBlockDesign}\ r\ (2r)$ and returns many relabelled copies on the same point set. Hanani’s spectrum and Witt’s sublines supply the two existence statements above. The general Erdős 722 existence problem at arbitrary ranks and block sizes remains open in the pinned file. [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

Alon studied packing pairs of partial designs. The earlier notebook obtains full regular-group packings at $k\ge 2r+1$, counts the failure of full random orbits at $k=2r$, and treats one prescribed point matching at the boundary. Here the critical block size supports a linear interval of consecutive powers of one cycle for every prescribed design, including at orders with small divisors. The quantitative constant comes from an explicit sufficient bound. Historical priority beyond the inspected sources is unestablished. [Alon, *Packing of partial designs*](https://web.math.princeton.edu/~nalon/PDFS/design.pdf) · [Higher-rank regular packings](HigherRankRegularPackings.md) · [All-translate collisions](https://github.com/vincentkoc/solved-conjectures/pull/988) · [Prescribed point matching](https://github.com/vincentkoc/solved-conjectures/pull/1015)

## Verification

Lean 4.33.1 kernel-replayed all 62 notebook modules across 71 direct notebook imports. A clean independent build reproduced all 9 new objects byte for byte. It also compiled 5 existing prerequisites. The other 48 inputs matched their earlier independent objects, sources and dependency hashes before fresh kernel replay. The axiom audit covered 64 new public declarations, 12 prerequisites and the pinned source statement. Eleven typed examples checked the pinned quantifiers, the common-labelling conclusion, full-cycle support, the number of disjoint powers, stable-block bounds and both canonical families. Only the original host existence declaration carries its placeholder axiom. The replay verified 282 host source blobs and their qualified objects against the [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb) and used [the pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
