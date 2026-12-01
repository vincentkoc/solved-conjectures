# Prime factors shared by equal sums of two fifth powers

Write $r(x)$ for the number of unordered positive representations $a^5+b^5=x$, $r_0(x)$ for the number with $\gcd(a,b)=1$, and $t(x)$ for the number of distinct prime divisors of $x$ congruent to $1\bmod 5$. At every $x$, two different primitive representations require at least **three** such primes. Two arbitrary representations require either three such primes or a prime $p$ with $p^5\mid x$. If $t(x)=0$, the only representable values are $2d^5$ with $d>0$, and each has exactly one representation. The existence of a double representation by positive fifth powers remains open. [Pinned Taxicab declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/Taxicab.lean) · [Obstructions](TaxicabQuinticOriginalObstructions.lean)

For a pair $z=(a,b)$ put $s_z=a+b$, $\lambda=5$ if $5\mid x$ and $\lambda=1$ otherwise, and $U_z=x/(\lambda s_z)$. For a primitive pair $U_z$ is a unitary divisor of $x/\lambda$. Its prime divisors all satisfy $p\equiv 1\bmod 5$ and are coprime to $s_z$. Indeed, if $5\mid x$, the cofactor $x/s_z$ contains exactly one factor of five. Every other prime divisor of the cofactor gives an element $-a/b$ of order five modulo that prime. Distinct primitive pairs at the same $x$ give incomparable, intersecting prime supports. Incomparability uses $s_z<2s_w$ and uniqueness of a pair at a fixed sum. Intersection follows from $s_z<U_z$ outside the value $x=2$. [Ramified factor](TaxicabQuinticCofactorPrimes.lean) · [Unitary divisors](TaxicabQuinticUnitaryPart.lean) · [Intersection](TaxicabQuinticIntersectingSupports.lean)

Sperner’s inequality and the exact decomposition by $d=\gcd(a,b)$ give
$$
 r_0(x)\le {t(x)\choose\lfloor t(x)/2\rfloor},\qquad
 r(x)=\sum_{d^5\mid x} r_0(x/d^5)\quad(x>0).
$$
Substitution gives an upper bound for every multiplicity in the original multiset predicate. At a least double value, the gcds of any two distinct representations are coprime. Otherwise dividing every entry by a common prime produces a smaller double value. Each imprimitive pair therefore uses a different prime whose fifth power divides $x$, so at that least value
$$
 r(x)\le {t(x)\choose\lfloor t(x)/2\rfloor}+\#\{p\text{ prime}:p^5\mid x\}.
$$
The original predicate allows repeated entries within a multiset and counts two orderings only once. The Lean equivalence with $n\le r(x)$ preserves both conventions. [Sperner bound](TaxicabQuinticSperner.lean) · [Multiset comparison](TaxicabQuinticMultisetCount.lean) · [Gcd layers](TaxicabQuinticGcdLayers.lean) · [Least value](TaxicabQuinticLeastValue.lean)

There is also a size bound on the common cofactor. For a nonempty set of $h$ representations let $G=\gcd_z U_z$. The divisibility $x/\lambda\mid G\prod_z s_z$ and $s_z^5\le16x$ imply $x^5\le(\lambda G)^5(16x)^h$. In particular every pair of distinct representations, including imprimitive ones, satisfies $x^3\le256\lambda^5 G^5$. For $x>204800000$, every nonempty set of at most four primitive representations has **one prime** congruent to $1\bmod5$ dividing all of its $U_z$. [Common cofactor bound](TaxicabQuinticCommonMagnitude.lean)

Lander, Parkin and Selfridge surveyed equal sums of like powers. Skinner and Wooley studied sums of two powers, and Browning treated the aggregate frequency of equal sums with coprimality restrictions. The bounds above concern representations of one specified integer and the prime factors shared at that integer. [Lander–Parkin–Selfridge](https://doi.org/10.1090/S0025-5718-1967-0222008-0) · [Skinner–Wooley](https://www.math.purdue.edu/~twooley/publ/1995%20tkp.pdf) · [Browning](https://doi.org/10.1006/jnth.2002.2800)

The catalog changed the representation predicate to require distinct multisets in the correction to the original entry. The entry here uses the corrected definition and compares the type of the existence question directly. [Catalog correction](https://github.com/google-deepmind/formal-conjectures/pull/5730) · [Original issue](https://github.com/google-deepmind/formal-conjectures/issues/2252) · [Live problem desk](https://lefttosolve.com/p/Taxicab.taxicab_for_5_2_2)

From the pinned Lake environment run `lake env python3 "$runner" TaxicabQuinticLeastValue`, where `runner` points to the [notebook replay script](../../../scripts/replay-research). The independent Lean 4.33.1 kernel replay checked the original host and ten notebook modules. All 36 named axiom reports used only `propext`, `Classical.choice` and `Quot.sound`.
