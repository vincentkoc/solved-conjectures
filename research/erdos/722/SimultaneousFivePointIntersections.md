# Simultaneous prescribed intersections of seven Steiner systems

Let $d\ge1$ and $v=16^d+1$. There is a carrier design $A=S(3,17,v)$ and a nonempty family $F$ of labelled $S(3,5,v)$ systems on the same points. Fix **any** $H\in F$. Choose a set $P$ of blocks of $H$ with at most one block inside each carrier of $A$. For **any six** subsets $S_1,\ldots,S_6\subseteq P$, there are six different systems $G_1,\ldots,G_6\in F$, all different from $H$, satisfying
$$
H\cap G_i=S_i,\qquad G_i\cap G_j=S_i\cap S_j\quad(i\ne j).
$$
Intersections here are sets of five-point blocks. With all six requests empty, the seven systems are pairwise block-disjoint. When all requests equal $S$, every pair among the seven shares exactly $S$. Overlapping, unequal requests can be mixed in the same tuple. [Lean theorem](Erdos722FivePointCompanionFamilies.lean)

Each reference system has $\binom v3/10$ blocks. We can mark one in each of the $m=\binom v3/680$ carriers. This support has maximum size under the stated restriction, since every five-point block has a unique carrier. For this $P$ there are at least $2^{6m}$ distinct ordered six-tuples of companions because the six intersections with $H$ recover the requests. At $v=17$ this gives $m=1$ and at least 64 tuples. At $v=257$ it gives $m=4112$ and at least $2^{24672}$ tuples. The counts concern labelled designs and ordered tuples. [One block per carrier](Erdos722OneBlockPerCarrier.lean) · [Counting by recovered intersections](Erdos722CompanionTupleCount.lean)

## The thirteen local options

Use the earlier cyclic $S(3,5,17)$ on the residues modulo 17 and designate $B=\{0,1,2,6,13\}$. A bounded search produced twelve explicit point permutations. The reference and the first six images all contain $B$, and each pair among these seven shares exactly $B$. Each of the last six images is block-disjoint from each of the other twelve systems. The Lean certificate checks bijectivity and all $\binom{13}{2}=78$ intersections. Companion $i$ uses image $i$ to keep $B$ and image $i+6$ to omit it, numbering the companions from 1. [Cyclic seed](Erdos722FiveIntersectionSeed.lean) · [Explicit permutations and intersection checks](Erdos722RootedCompanionConfigurations.lean)

Multiplication by each of $1,9,4,2$ preserves the design. The translates of the four resulting images of $B$ cover its 68 blocks. Thus every requested block is an affine image of $B$ under a design automorphism. Apply the same automorphism to all chosen images. This transports all the pairwise equalities at once. [Affine action](Erdos722BlockTransitiveSeventeen.lean) · [Six local companions](Erdos722SixLocalCompanions.lean)

## Passing to the full point set

Take the projective sublines over the field of order 16 as carriers and independently label a copy of the local design on each carrier. Every triple has a unique carrier. Every five-point refinement block consequently also has a unique carrier, which makes intersections of whole systems computable one carrier at a time. Start with the labels of the specified $H$. On an occupied carrier take the six local options selected by membership in the six requests. On an empty carrier use all six omitting options. Compose with the reference labels and take the unions. Each local table has 68 blocks while the support contains at most one per carrier, so equality of two output systems, or equality with the reference, would contradict the prescribed intersection on a carrier. [Projective sublines](../Erdos722ProjectiveSublines.lean) · [Assembly](Erdos722SimultaneousIntersectionAssembly.lean) · [Prescriptions for an arbitrary index type](Erdos722PrescribedCompanions.lean)

## Scope and sources

The pinned Erdős 722 statement ranges over all sufficiently large admissible orders for every $1\le r<k$. Keevash proved that existence theorem. The present result uses the canonical `Finset.IsBlockDesign 3 5` predicate at the particular orders $16^d+1$. Its additional assertion concerns simultaneous, exact block intersections. The earlier notebook construction supplies one prescribed partner and an interval for the number of common blocks. Six separate invocations of that theorem do not determine how the partners intersect one another. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Earlier one-partner theorem](FivePointIntersectionPrescriptions.md)

Yan and Zhou give orthogonal pairs at orders including this sequence. Ebert studies common blocks of inversive planes. Amjadi and Soltankhah study three rank-two Steiner triple systems sharing a flower. Here six independently specified subsets of a carrier transversal determine all 21 pairwise intersections of seven rank-three systems. The notebook makes no priority claim for the underlying designs or the disjoint-pair special case. [Yan and Zhou](https://doi.org/10.1016/j.jcta.2023.105782) · [Ebert](https://doi.org/10.1016/0012-365X%2894%2990374-3) · [Three-way flower intersections](https://dmtcs.episciences.org/en/articles/5706)

The Left to Solve catalogue lists three completed substeps for Erdős 722, H2, H3 and H4. The Open Math Agents reduction and those proofs address the host existence problem. DeepMind’s related packing PR concerns the Erdős–Hanani asymptotics. The live tracker and notebook searches found no prior result with these six simultaneous prescriptions. [Left to Solve](https://lefttosolve.com/p/Erdos722.erdos_722) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [DeepMind packing PR](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [Canonical design predicate](https://github.com/google-deepmind/formal-conjectures/pull/5495)

Lean 4.33.1 rebuilt all 19 notebook modules from source at the pinned revisions and independently kernel-replayed each object. The eight new modules matched their development objects byte for byte. Seven typed examples compared the host quantifiers, construction and numerical specializations, including the disjoint choice and the two tuple bounds. All 23 new public declarations and four earlier inputs use only `propext`, `Classical.choice` and `Quot.sound`. The canonical host conjecture retains its existing `sorryAx`. An independent calculation starting from the published incidence rows checked 680 triples, 5,304 transported pair intersections and all 4,352 local assignments across the 68 root choices.

From the pinned Formal Conjectures Lake environment, set `runner` to the notebook's `scripts/replay-research` and run

```bash
lake env python3 "$runner" Erdos722FivePointCompanionFamilies
```
