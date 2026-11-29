# Labelled subgroup counts for Steiner quadruple fillings

Fix \(d\ge3\) and a maximal member of the four-fibre path family on \(4\cdot2^d\) labelled points. Count subgroups of its point automorphism group that contain all uniform fibre translations and occur as the **full** point automorphism group of another filling. Each subgroup counts once, however many fillings realize it. Distance is the least number of base blocks whose Latin tables must change from the fixed maximal member. [Group definition and parametrization](Erdos722LabelledGroupCoordinates.lean) · [Index and distance census](Erdos722LabelledSubgroupCensus.lean) · [Earlier reachability criterion](SteinerUniformPointGroupSpectrum.md)

| Points | Total subgroups | 0 edits | 1 edit | 2 edits | 3 edits | 4 edits |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 1,090 | 1 | 49 | 514 | 526 | 0 |
| 64 | 56,725 | 1 | 165 | 7,433 | 46,350 | 2,776 |

The formula holds for every choice of gauge and offsets in the maximal member. The 32-point row was previously an independent enumeration. Lean now derives both rows from the general count. [Numerical theorems](Erdos722SixtyFourPointCensus.lean)

## Multiplicity of one profile

Write \(X=\mathbb F_2^d\). The earlier reachability theorem assigns a unique pure row space \(W\le X^2\) to each counted subgroup. Its first, second and diagonal direction spaces have the same pairwise intersection \(K\). In \(X/K\) they give an ordered triple of pairwise-disjoint subspaces \(U,V,T\). Conversely, taking preimages of any such triple and forming its pure rows recovers a unique \(W\). [Bijection over a fixed common space](Erdos722CommonCoreCoordinates.lean) · [Coordinates for all row spaces](Erdos722QuotientAxisProfiles.lean)

Let \(k=\dim K\), let \(a,b,c\) be the dimensions of \(U,V,T\), and put \(h=a+b+c-\dim(U+V+T)\). Write \(F(n,r)=\prod_{i=0}^{r-1}(2^n-2^i)\) for the number of ordered independent \(r\)-tuples, taking \(F(n,r)=0\) for \(r>n\) and \(F(n,0)=1\). Write \(G_r=F(r,r)\). The number of labelled subgroups with this profile is
\[
  \frac{F(d,k)\,F(a,h)F(b,h)F(c,h)\,F(d-k,a+b+c-h)}
       {G_k G_h G_a G_b G_c}.
\]
Take the count to be zero when \(k>d\) or \(h>\min(a,b,c)\). Summing over \(0\le k,a,b,c,h\le d\) counts every subgroup. Its relative index inside the maximal point group is \(2^{2k+a+b+c}\). For \(k>0\) its distance is \(\lceil(2k+a+b+c)/2\rceil\). For \(k=0\) it is \(\lceil a/2\rceil+\lceil b/2\rceil+\lceil c/2\rceil\). For example, with \(d=4\), the profile \((0,1,1,1,1)\) contributes 210 groups of index 8. The profile \((1,1,1,1,1)\) contributes 630 of index 32. Both require three edits. [Multiplicities](Erdos722SlopeProfileMultiplicity.lean) · [Ranks and edit costs](Erdos722SlopeProfileGeometry.lean) · [Finite summation](Erdos722FiniteProfileSums.lean)

## Counting the relations

There are \(F(d,k)/G_k\) choices for \(K\). Choose bases in the three quotient axes. They define a map from a direct sum of coordinate spaces of dimensions \(a,b,c\) into \(X/K\). Its kernel has dimension \(h\). Each coordinate projection is injective on this kernel. A nonzero relation with a zero coordinate would contradict independence inside an axis or disjointness of two axes. Conversely, these three injectivity conditions give the required independence and disjointness. [Pairs and kernels](Erdos722ThreeSubspaceSums.lean) · [Correspondence with framed triples](Erdos722FramedSubspaceTriples.lean)

An ordered basis of the kernel projects to three independent \(h\)-tuples. Every choice of these tuples defines a kernel with a distinguished basis. Dividing by \(G_h\) gives \(F(a,h)F(b,h)F(c,h)/G_h\) possible kernels. For a fixed kernel, embedding the quotient of the direct sum into \(X/K\) supplies the factor \(F(d-k,a+b+c-h)\). Dividing by the three axis basis counts removes the auxiliary choices. The kernel, range and frame arguments include dimension zero. [Relation spaces](Erdos722TransverseRelationSpaces.lean) · [Maps with a fixed kernel](Erdos722FramesByKernel.lean) · [Count of disjoint triples](Erdos722DisjointTripleCensus.lean)

## Scope and checks

These designs satisfy the pinned predicate `Finset.IsBlockDesign 3 4`. DeepMind asks for every \(1\le r<k\) and every sufficiently large admissible order. Keevash proved that existence theorem. The census concerns labelled subgroups in one four-fibre construction. Zinoviev and Zinoviev give the underlying quadrupling construction. Krotov and Potapov study order-four Latin hypercubes, and Brenner treats the classical linear-algebra problem of subspaces in relative position. Historical priority for the subgroup counts in this family is unestablished. [Pinned theorem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Quadrupling](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Latin hypercubes](https://doi.org/10.1137/070697331) · [Brenner](https://doi.org/10.1016/0021-8693(67)90016-6)

The live DeepMind automorphism discussion concerns exclusions for \(S(6,7,23)\). Left to Solve and the Open Math Agents reductions concern existence. Searches there and in the personal notebook found no previous general labelled subgroup census for this family. [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Large Steiner systems PR](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Preceding notebook classification](https://github.com/vincentkoc/solved-conjectures/pull/613)

An independent enumeration generated the 16 subspaces of \(\mathbb F_2^3\) and 67 subspaces of \(\mathbb F_2^4\). It examined every ordered triple, retained those with equal pairwise intersections and built the actual binary rows. Every row space was distinct and had the predicted rank. All 40 occupied profiles in dimension three and all 86 in dimension four matched the formula, as did the zero counts in both finite boxes.

With Lean 4.33.1 the 17 new modules rebuilt byte-for-byte. Independent kernel replay covered all 251 notebook modules in the import closure and the pinned host file. All 105 new public declarations and five dependency declarations passed the axiom audit with at most `propext`, `Classical.choice` and `Quot.sound`. One comparison checks the exact host signature. Eight further examples check the design predicate and numerical or geometric boundary cases. From the pinned Formal Conjectures checkout run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722SixtyFourPointCensus`, where `NOTEBOOK` is the notebook repository root.
