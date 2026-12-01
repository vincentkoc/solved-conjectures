# Two point residues determine the projective semilinear group

Let \(K\) be a finite field and \(E,F\) proper subfields, each with more than two elements. On the projective line over \(K\), choose any two distinct points \(t,s\). Suppose a point permutation sends every \(E\)-subline through \(t\) to an \(E\)-subline and every \(F\)-subline through \(s\) to an \(F\)-subline. Such permutations are exactly \(\mathrm{P}\Gamma\mathrm L_2(K)\). The points may move and the subfields may differ. Here a point residue, called a pencil in the Lean declarations, means all blocks containing the named point. The labelled theorem includes the actual Steiner predicates \(S(3,|E|+1,|K|+1)\) and \(S(3,|F|+1,|K|+1)\) for any bijective labelling of the points. This proves a symmetry statement for the classical subline construction within the pinned Erdős 722 problem. [Labelled equivalence](Erdos722LabelledSublinePencils.lean) · [Witt subline design](../Erdos722ProjectiveSublines.lean) · [Pinned host statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

Halevi and Kaplan prove the global chain-preserver theorem using affine geometry and inversion in Theorem 2.14. In the local proof, send the first point to infinity and recover affine lines from Steiner triple uniqueness. Secants recover planes, parallel lines recover addition, and a point outside the line handles dependent directions. Repeat at the second point after inversion. Hua's identity for the resulting two additive maps recovers multiplication. In odd characteristic this follows by polarization, and in characteristic two squaring is bijective on the finite field. These arguments credit the classical geometry and identity. Historical priority for the two-point formulation is unestablished. [Halevi and Kaplan](https://doi.org/10.1017/S0305004119000021) · [Local affine argument](Erdos722PencilInducedLines.lean) · [Reciprocal criterion](Erdos722FiniteReciprocalRigidity.lean)

Write \(q=|K|,\ b=|E|=p^e,\ n=[K:E]\). For a prescribed first point the exact number passing that test is
\[
 (q+1)q\,e\prod_{j=0}^{n-1}(q-b^j).
\]
At any distinct second point the fraction of these candidates that pass is
\[
 \frac{n}{\prod_{j=1}^{n-1}(q-b^j)}.
\]
The denominator exceeds \(n\) for every eligible proper subfield. The factor \(q+1\) in the first count allows any image for the tested point. All candidates fixing the point and the affine origin are parametrized by a subfield automorphism and an invertible \(E\)-linear transformation. For \(q=16,\ b=4\), exactly 97,920 permutations pass the first test and 16,320 pass both, a fraction of \(1/6\). [Counts](Erdos722PencilStabilizerCounts.lean) · [Relative fraction](Erdos722PencilAcceptanceRatio.lean) · [17-point example](Erdos722OrderSixteenPencils.lean)

A permutation outside the projective semilinear group can pass at only one point, even when each point is tested with a separately chosen eligible subfield. For the same subfield at every point, the number passing exactly once is \((q+1)(N_1-N_2)\), where \(N_1\) and \(N_2\) count success at one and two prescribed points. Every point admits such exceptions. At subfield order two the blocks are triples, and at full ambient order the only block is the entire line. Every permutation passes either degenerate test. [Exceptional permutations](Erdos722IsolatedPencilTests.lean) · [Counting single successes](Erdos722SingleAcceptedPole.lean) · [Degenerate cases](Erdos722DegenerateSublinePencils.lean)

## Replay

In the pinned Formal Conjectures Lake environment, pass `Erdos722LabelledSublinePencils Erdos722SingleAcceptedPole Erdos722OrderSixteenPencils Erdos722DegenerateSublinePencils` to the notebook’s `scripts/replay-research`. The independent replay checked 74 modules with 89 import edges, including all 27 new source modules. All 88 new declarations and the 15 audited prerequisites used only `propext`, `Classical.choice` and `Quot.sound`. Fourteen typed comparisons include the original host statement, whose existing `sorryAx` is confined to the separate comparison.
