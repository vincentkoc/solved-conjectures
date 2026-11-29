# Possible fibre sizes of a one-hole root

Let \(V\) be a finite binary vector space, and suppose \(B+B=V\setminus\{u\}\), with \(u\ne0\). In \(\mathbb F_2\times V\), square the set with rows \(\{0\}\) and \(B\). Among all roots \(A\) with \(|A|<|B|+1\), the possible sizes of the smaller of the two fibres are exactly
\[
\{4,8\}\ \cup\ \{10,11,12,\ldots\}.
\]
For every such size \(c\) and **every** integer \(d\ge160c^2\), there is a binary cube and a root with fibre sizes exactly \(c,d\). Its cardinality is \(c+d\), and the maximum root has \(cd+1\) elements. [Exact spectrum](root-fibre-sizes/Green51SmallerFibreSpectrum.lean) · [Prescribing the two sizes](root-fibre-sizes/Green51FibrePartnerRoots.lean)

Both fibres satisfy the same restriction. If \(4\nmid |B|\), every nonmaximum root satisfies \(10|A|\le |B|+100\). For odd \(|B|\) the bound is \(11|A|\le |B|+121\). Indeed, the fibre sizes multiply to \(|B|\), and factors \(c,d\ge r\) satisfy \(r(c+d)\le cd+r^2\). [Divisor bounds](root-fibre-sizes/Green51FibreDivisorBounds.lean)

## Why five, six, seven and nine fail

Every pair of distinct labels in a nonsingleton fibre extends to four distinct labels summing to \(u\). Also \(u\) is nonzero and differs from the sum of any two labels in that fibre. Label one initial block by \(0,1,2,3\). Encode a proposed block relation by the four label bits together with a bit for \(u\). Taking the symmetric difference of two zero relations gives another zero relation. A branch ends if these relations imply \(u=0\), equality of two distinct labels, or a two-label sum equal to \(u\). [Completion lemma](root-orbits/Green51ComplementaryFibrePairs.lean) · [Encoding](root-fibre-sizes/Green51FibreRelationValues.lean) · [Application to an actual fibre](root-fibre-sizes/Green51RequiredFibreSizes.lean)

At each remaining node, choose an uncovered pair and test every disjoint completing pair. The certificates for the four sizes contain 1, 4, 20 and 817 pair choices, respectively. The Lean kernel checks each trace and the proof that a successful refutation excludes every model in every dimension. A separate enumeration fixes a translated affine basis and checks all remaining labels and possible directions. It finds no admissible direction at the four excluded sizes. [Checker soundness](root-fibre-sizes/Green51BinaryRelationCertificates.lean) · [Small certificates](root-fibre-sizes/Green51SmallFibreCertificates.lean) · [Nine-point certificate](root-fibre-sizes/Green51NinePointCertificate.lean)

## Why every listed size occurs

Explicit rows of sizes \(4,8,10,16\) miss one sum in binary spaces of orders \(8,16,32,64\). To double a row \(C\) containing zero, take \(C\) in the first layer and replace zero by \(u\) in the second. Their cross-sums fill the entire original space. Their internal sums still miss exactly \(u\). Extending a one-hole row inside a maximal transversal realizes every intermediate size. Together these constructions give every listed \(c\) in a space of order at most \(4c\). [Finite rows](root-fibre-sizes/Green51ExplicitFibreSizes.lean) · [Doubling](root-fibre-sizes/Green51OneHoleDoubling.lean) · [Size intervals](root-fibre-sizes/Green51FibreSizeIntervals.lean)

If that space has order \(q\), field multiplication on \(\mathbb F_q^2\) supplies all labels at every nonzero displacement. Use the earlier disjoint axis sets with one axis of size four and the other of size \(2^j\). The seed uses \(q^2(6+2^j)\) points, with room for \(4q^2\,2^j\) points. These intervals cover every integer from \(10q^2\) onward. Extending the seed to the prescribed size gives the opposite fibre of the actual root. [Axis support](root-fibre-sizes/Green51FibrePartnerIntervals.lean) · [Sparse graph construction](SPARSE-ROOT-WITNESSES.md)

The modified sumset and its maximum orbit are defined in the earlier one-hole classification. For the primitive-set terminology see Abboud, Fischer, Safier and Wallheimer, Lemma 3.4. [One-hole roots](ONE-HOLE-ROOT-ORBITS.md) · [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SmallerFibreSpectrum` in the pinned Formal Conjectures Lake environment.
