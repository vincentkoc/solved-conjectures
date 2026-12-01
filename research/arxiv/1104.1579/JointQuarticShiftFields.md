# Joint splitting fields of shifted Jones quartics

For odd \(t\ge1\) and shift \(k\ge0\), let
\[
 f_{t,k}(X)=X^4+X^3+X^2+X+c_{t+2k},\qquad c_n=2(2^n+1)/3 .
\]
For a finite set \(A\) of shifts, let \(L_{t,A}\) be the splitting field over \(\mathbb Q\) of the product of these quartics. In each of the following cases, the Galois group acts as the **full product** of the permutation groups on the four roots at each shift. The field degree is \(24^{|A|}\).

- If \(A\subseteq\{0,\ldots,H\}\), every odd \(t\ge1024(H+1)^2\) qualifies. This covers all subsets at the same threshold. [Growing shift window](CunninghamJonesFullQuarticWindow.lean)
- If \(|A|\le3\) and the shifts are pairwise distinct modulo 15, **every** odd \(t\ge1\) qualifies, with no bound on the shifts. In particular every three consecutive quartics have joint degree \(24^3=13{,}824\). [Unrestricted pairs and triples](CunninghamJonesUnrestrictedQuarticTriples.lean)

The quartics are the actual Jones polynomials over \(\mathbb Q\). The [individual quartic classification](PositiveQuarticGaloisGroups.md) gives degree 24 for each factor. The joint assertions rule out common subextensions that could otherwise reduce the degree of the product. DeepMind's integer conjectures require infinitely many seeds giving each exact chain length with a nonprime next term, and both remain open. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned exact chain predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## From resolvents to joint automorphisms

The three pairings of four roots give the cubic resolvent \(Y^3-Y^2+(1-4c)Y+3c-1\), whose discriminant is \(\Delta(c)=256c^3-203c^2+88c-16\). Independence of the resolvent discriminants modulo squares gives a quadratic subextension of degree \(2^{|A|}\) and a cubic-resolvent compositum of degree \(6^{|A|}\). Both lie in the quartic compositum. [Field restrictions](CunninghamJonesQuarticResolventBank.lean) · [Four-root pairings](CunninghamJonesQuarticVieta.lean) · [Conrad on cubic and quartic Galois groups](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf)

Write \(G\) for the quartic group and \(N\) for the kernel of restriction to the quadratic subextension. The order of \(N\) is divisible by \(3^{|A|}\). On deleting any one coordinate, the remaining permutation groups have only \(|A|-1\) factors of three in their combined order. The kernel of this projection therefore contains an element acting as a three-cycle at the omitted coordinate alone. Because \(N\) is normal and \(G\) surjects onto the full symmetric group on each individual root set, the conjugates give all three-cycles at that coordinate. They generate the alternating group. This puts \(A_4^{|A|}\) inside the image of \(N\), giving \(|G|\ge 12^{|A|}2^{|A|}\). The faithful root action gives the matching upper bound. [Coordinate isolation](CunninghamJonesFourLetterKernelSlices.lean) · [Product criterion](CunninghamJonesFourLetterBankCriterion.lean)

## Independence of the discriminants

For \(t=2u+1\), write \(s=4^{H-k}\) and \(Y=64\cdot 2^{H+u}\). A positive integer square times \(3\Delta(c_{t+2k})\) is
\[
 Y^6+3708sY^4+5849088s^2Y^2+3204448256s^3.
\]
As cubics in \(Y^2\), the factors are irreducible by reduction modulo 11, distinct at different shifts, and nonzero at zero. The product after substituting \(Y^2\) is separable. At the stated threshold a coefficient bound and the integral square-gap estimate exclude an integer square value for every nonempty subproduct. This proves independence for even selections. For odd selections, each \(\Delta(c)/4\) is congruent to 5 modulo 8, so its odd subproducts cannot be squares. [Integral cubic models](CunninghamJonesQuarticBankAtoms.lean) · [Separation](CunninghamJonesQuarticBankSeparation.lean) · [Coefficient bounds](CunninghamJonesQuarticBankHeights.lean) · [Square gap](CunninghamJonesQuarticWindowEstimate.lean) · [Odd selections](CunninghamJonesQuarticOddDiscriminants.lean) · [Specialization identity](CunninghamJonesQuarticWindowDiscriminants.lean)

For banks of at most three shifts there is only one other possible size of relation, namely a pair. At \(7,11,31,41,61,151,331,1321\) the powers of four repeat with period dividing 30. On counters in distinct classes modulo 15, at least one of these primes gives opposite nonzero quadratic characters for the two scaled discriminants. Their product is a nonsquare at that prime. The finite character table and its separation property are both proved in Lean. [Residue signatures](CunninghamJonesQuarticResidueSignatures.lean)

A separate integer computation checked the normalization and the unit modulo 8 at 700 quartics, with \(0\le k\le9\) and odd \(1\le t\le139\). None of the 71,610 nonempty subproducts in those windows was square. These finite checks do not bound the exceptional exponents for arbitrary banks.

Lean 4.33.1 independently rebuilt and kernel-replayed 103 notebook modules against 282 recursively checked pinned upstream sources. All 84 named declarations appeared among 297 axiom reports. Four reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesUnrestrictedQuarticTriples)
~~~

Codex assisted with the formalization.