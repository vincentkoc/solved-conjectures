# Unmarked conjugacy of Steiner quadruple-system point groups

On \(4\cdot2^d\) points, \(d\ge3\), the four-fibre path construction realizes \(C_d\sim d^5/1440\) **conjugacy classes of full point automorphism groups** below a fixed maximal filling. The counted groups contain every uniform translation in the fibre coordinates of that filling. Conjugation may use any permutation of the labelled points. At 32 points the 1,090 distinct labelled subgroups fall into 17 classes. At 64 points the 56,725 labelled subgroups fall into 33. Different designs can realize the same group. [Precise family](Erdos722LabelledGroupCoordinates.lean) · [Previous labelled census](SteinerLabelledSubgroupCensus.md) · [Unmarked class count](Erdos722SteinerUnmarkedPointGroups.lean)

## The complete invariant

In the binary base \(V=\mathbb F_2^d\), a pure row space defines three subspaces \(U_1,U_2,U_3\). They consist of the directions on which every surviving motion has constant first, second or diagonal binary coordinate, respectively. Each pair has the same intersection \(K\). Two attainable full point groups are conjugate exactly when they have the same three invariants.

- \(\dim K\),
- the unordered triple \(\{\!\{\dim U_1,\dim U_2,\dim U_3\}\!\}\), with repetitions,
- \(\dim(U_1+U_2+U_3)\).

The result allows different maximal gauges and block offsets on the two sides. The converse constructs a conjugator whose expression in the two fibre charts normalizes the maximal translation group. [Unmarked criterion and constructive converse](Erdos722UnmarkedSubgroupConjugacy.lean) · [Realization on the design points](Erdos722RealizedSlopeEquivalence.lean)

For necessity, the four-point fibres are the orbits of the group. At a base site \(x\), a nonzero binary coordinate \(i\) defines a character by evaluating the translation word there. Two site-character pairs \((x,i)\) and \((y,j)\) give the same function on the group exactly when \(i=j\) and \(x+y\in U_i\). The corresponding class visits \(2^{\dim U_i}\) sites. A conjugator may permute the three characters differently at different sites, and still preserves the three class sizes through any given site. Join two sites when they share a character. Sites reachable in three steps form a coset of \(U_1+U_2+U_3\). This recovers the span dimension from the action. [Character test](Erdos722SlopeCharacterClasses.lean) · [Transport by arbitrary point bijections](Erdos722UnmarkedCharacterTransport.lean) · [Three-step characterization](Erdos722IntrinsicAxisProfile.lean)

The full centralizer of any binary row subgroup has order
\[
4^{2^d}\big((2^k)!\big)^{2^{d-k}},\qquad k=\dim K.
\]
Independent translations are available on each four-point fibre. The base fibres can also be permuted independently within each coset of \(K\). This order increases strictly with \(k\), recovering the remaining dimension. Conversely, quotient by \(K\). For the three pairwise-disjoint quotient subspaces, the kernel of their addition map projects injectively to each factor. Match these kernels by a linear isomorphism, extend its coordinate projections, and lift the resulting change of quotient coordinates across \(K\). This constructs the common linear change of base. The triple-subspace decomposition is classical. [Centralizer order](Erdos722RowCentralizerOrder.lean) · [Intrinsic common dimension](Erdos722IntrinsicCommonDimension.lean) · [Matching transverse relations](Erdos722TripleRelationEquivalence.lean) · [Lifting the quotient](Erdos722CommonTripleEquivalence.lean) · [Brenner](https://doi.org/10.1016/0021-8693(67)90016-6)

## The parent normalizer and equal-order witnesses

In untwisted coordinates the maximal point group consists of the shifts \((x,z)\mapsto(x,z+f(x))\) for all affine \(f:V\to\mathbb F_2^2\). Its full symmetric-group normalizer has precisely the maps
\[
(x,z)\longmapsto (b(x),Az+t(x)),\qquad b\in\mathrm{AGL}(d,2),\
 A\in\mathrm{GL}(2,2),\quad t:V\to\mathbb F_2^2.
\]
Its order is \(4^{2^d}\,6\,2^d\prod_{j<d}(2^d-2^j)\). The coordinate theorem holds for \(d\ge2\), with the labelled design application at \(d\ge3\). The proof applies a normalizer to complementary affine indicators. Two affine fields with complementary supports force a constant nonzero value on each support. Intersecting the supports forces the same fibre-linear map at every site, and transformed coordinate functions then recover affine completion on the base. Berger and Charpin proved the classical affine coordinate-permutation theorem for generalized Reed–Muller codes. Here the acted-on points, fibre translations, and labelled design group are explicit. [Complementary supports](Erdos722ComplementaryAffineSupports.lean) · [Labelled normalizer](Erdos722LabelledMotionNormalizer.lean) · [Order](Erdos722MotionNormalizerOrder.lean) · [Berger and Charpin](https://doi.org/10.1016/0012-365X(93)90321-J)

For every \(3m\le d\), the construction realizes \(m+1\) pairwise nonconjugate full groups with the same order \(4^{d+1}/2^{3m}\), centralizer order \(4^{2^d}\), and least number \(3\lceil m/2\rceil\) of base-block edits. Take the common core zero, give all three axes dimension \(m\), and vary the dimension of the relation space from \(0\) to \(m\). For \(d=3,m=1\), a coplanar triple of distinct lines and three independent lines give two groups of order 32. Both centralizers have order 65,536. Their three-step components have four and eight sites. [Growing equal-order family](Erdos722NonconjugateSteinerFamilies.lean)

## Counting the classes

Sort the residual axis dimensions after removing the common core and the relation dimension. Write the smallest residual dimension as \(u\), and the successive gaps as \(v,w\). With core dimension \(k\), unused dimension \(t\), and relation dimension \(h\), the class parameters are exactly the nonnegative solutions of
\[
k+t+3u+2v+w+2h=d.
\]
Every solution is realized by a filling with the canonical predicate \(\mathrm{IsBlockDesign}\ 3\ 4\). The corresponding generating function is \(1/((1-x)^3(1-x^2)^2(1-x^3))\). The Lean proof gives the parameter bijection and a finite binomial sum directly. Splitting five parameters into residue classes yields 648 summands. For \(d\ge21\) it proves
\[
(d-21)^5\le1440 C_d\le(d+30)^5.
\]
In particular the quintic limit holds for every dimension-dependent choice of gauges and block offsets. [Class bijection](Erdos722SteinerConjugacyClasses.lean) · [Finite sum](Erdos722ConjugacyResidueCount.lean) · [Uniform bounds and limit](Erdos722ConjugacyClassGrowth.lean)

## Scope and verification

The pinned Erdős 722 statement quantifies over every \(1\le r<k\) and all sufficiently large admissible orders. Keevash proved that existence theorem. This result classifies point groups in the designated rank-three, block-size-four construction. Zinoviev and Zinoviev treat quadrupling, and Krotov and Potapov study Latin hypercubes of order four. Historical priority for the specialized group classification is unestablished. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Quadrupling](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Latin hypercubes](https://doi.org/10.1137/070697331)

Live duplicate checks on 29 November 2026 found the Kramer–Mesner elimination for \(S(6,7,23)\), the large-systems statement, and Open Math Agents' general existence decomposition. Left to Solve lists the host as research solved. The preceding notebook result counted distinct labelled subgroups with parity-dependent growth. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Labelled asymptotics](https://github.com/vincentkoc/solved-conjectures/pull/635)

Direct binary linear-algebra enumeration on the 220 and 9,733 unordered axis triples with equal pairwise intersections in dimensions three and four gives 17 and 33 orbits. Direct enumeration of the two 32-point actions gives the centralizer and component sizes above. An independent coefficient recurrence agrees with the 648-term formula through \(d=140\), including \(C_{30}=35{,}979\), \(C_{60}=802{,}582\) and \(C_{120}=21{,}170{,}163\).

The independent Lean 4.33.1 build replayed all 274 notebook modules in the import closure, the pinned Erdős 722 source, and three imported Formal Conjectures modules. All 24 new proof objects reproduced byte-for-byte. Eleven additional examples checked the literal host statement, dimensions at the lower boundaries, numerical values and theorem scope. The audit covered all 140 new public declarations and ten imported declarations in both builds. Eight were axiom-free. The others used subsets of `propext`, `Classical.choice` and `Quot.sound`. The pinned host statement separately reports `sorryAx`. From the pinned Formal Conjectures checkout run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722NonconjugateSteinerFamilies`. [Replay runner](../../../scripts/replay-research)
