# Common blocks of two Steiner systems under a random permutation

Fix two Steiner systems \(D,T\) of type \(S(3,5,v)\) on the same \(v\) points, with \(v\ge10\). Choose a point permutation \(g\) uniformly from all \(v!\) permutations. The common-block count \(Z=|gD\cap T|\) has the following mean and variance, even when \(D=T\) or the systems are nonisomorphic.
\[
 \mu=\frac{v(v-1)(v-2)}{30(v-3)(v-4)},\qquad
 \operatorname{Var}(Z)=\mu(1+\delta_v),\qquad
 \delta_v=\frac{16v^4-300v^3+2084v^2-6312v+6912}
 {(v-3)(v-4)(v-6)(v-7)(v-8)(v-9)}.
\]
The proof sums the literal cardinality over \(\operatorname{Perm}(\operatorname{Fin} v)\). It gives \(\delta_v>0\), and for \(v\ge17\) it places \(\delta_v\) strictly between \(16/(v-9)^2\) and \(16/(v-10)^2\). More precisely \(v^2\delta_v\to16\) and \(v(v^2\delta_v-16)\to292\). [Mean and raw second moment](Erdos722GlobalOverlapMoments.lean) · [Closed variance](Erdos722ClosedOverlapVariance.lean) · [Brackets](Erdos722OverlapVarianceBrackets.lean) · [Expansion](Erdos722GlobalVarianceExpansion.lean)

For each fixed pair and every \(\epsilon>0\), the fraction of permutations with \(|Z-\mu|\ge\epsilon\mu\) is at most \(30(1+16/(v-10)^2)/(\epsilon^2 v)\) for \(v\ge17\). The two extreme permutations satisfy \(\min Z<\mu<\max Z\) and \((\max Z-\mu)(\mu-\min Z)\ge\mu(1+\delta_v)\) for \(v\ge10\). [Relative tail](Erdos722RelabelledOverlapTail.lean) · [Two discrepancy witnesses](Erdos722GlobalOverlapDiscrepancy.lean)

## Why carrier-preserving permutations are exceptional

Put \(q=4^d,\ v=q^2+1\), where \(d\ge32\) and \(1\le a\le\operatorname{tiltRank}(d)\). The quadratic construction supplies a master \(S(3,q+1,v)\) and at least \(2^{16adq^2}\) refinements of type \(S(3,5,v)\). For every two distinct members, **every** permutation preserving the master sends the first to an intersection of more than \(v\mu/4\) blocks with the second. For each fixed pair, at most \(2560/v^3\) of all point permutations reach that threshold. The threshold is asymptotic to \(v^2/120\), whereas the global mean is asymptotic to \(v/30\). The family and its carrier-preserving lower estimate come from the earlier centered packing. Comparing its local mean with the global mean gives the separation. [Earlier construction](CenteredSteinerOverlap.md) · [Comparison of scales](Erdos722CarrierOverlapScale.lean) · [Upper-tail count](Erdos722RareLargeOverlaps.lean) · [Family theorem](Erdos722SteinerGlobalOverlap.lean)

## Counting the second moment

For any fixed block, let \(c_i\) count other blocks meeting it in \(i\) points. Two different blocks share at most two points. Counting flags through zero, one and two points of the fixed block gives
\[
 c_0=(v-5)(v^2-23v+162)/60,\qquad
 c_1=5(v-5)(v-14)/12,\qquad c_2=10(v-5)/3.
\]
Among all five-subsets, the corresponding shell sizes are \(s_i=\binom5i\binom{v-5}{5-i}\). Once a source block has landed in \(T\), a fixed neighbor in class \(i\) lands in \(T\) with probability \(c_i/s_i\). The stabilizer of the first block acts transitively on the shell. Counting ordered pairs therefore gives \(\mathbb E[Z^2]=\mu(1+\sum_{i=0}^2c_i^2/s_i)\). [Flag equations](Erdos722IntersectionFlagMoments.lean) · [Three local degrees](Erdos722FiveIntersectionDegrees.lean) · [Permutation orbits](Erdos722OrderedBlockPairOrbit.lean) · [Conditional hit count](Erdos722IntersectionConditionalHits.lean) · [Second-moment sum](Erdos722ExactSecondHitMass.lean)

Mendelsohn established the classical intersection equations. Bollobás and Scott study intersections under random relabelling and positive and negative discrepancies for uniform hypergraphs. The notebook contribution is the checked five-point calculation and its quantitative comparison on the constructed family. Historical priority for the closed formula is unestablished. [Mendelsohn](https://doi.org/10.4153/CJM-1970-117-0) · [Bollobás and Scott](https://arxiv.org/abs/1408.6348)

## Scope and verification

The host asks for eventual existence at **all** admissible orders for every fixed \(1\le r<k\). The moment theorem assumes two instances of the canonical \(\mathrm{IsBlockDesign}\ 3\ 5\) predicate. The family theorem supplies such instances at the stated orders using the notebook's construction. Keevash proved the general existence theorem. The live duplicate check covered the DeepMind issue and PR indices, the Left to Solve solved index and Open Math Agents. The indexed parent reductions concern existence and admissibility. The merged H3 proof constructs an integral solution to Wilson’s incidence equations. [Pinned host statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Host formalization](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505) · [Wilson incidence equations](https://github.com/lefttosolve2/open-math-agents/pull/39989)

An independent finite-field calculation generated the projective images of the five-point subline over the fields of sizes 16 and 64. It checked every triple exactly once and all 4,624 and 19,079,424 ordered block pairs. As a second check, it counted extensions of two prescribed block images by multiplying the factorials of the intersection, the two differences and the complement. Dividing by \(v!\) gave raw second moments \(136/91\) and \(7978464/1041941\). At \(v=17\) the three neighbor counts were \(12,15,40\) and the variance was \(7752/8281\). At \(v=65\) the counts were \(2892,1275,200\) and the variance was \(4574512800/1970310431\).

Lean 4.33.1 rebuilt all 105 notebook modules in the selected closure and replayed every compiled object by its exact name. The 17 new objects matched the strict development build byte for byte. The axiom audit covered 53 new public declarations and five prior inputs. All used only `propext`, `Classical.choice` or `Quot.sound`, and one new declaration was axiom-free. Eighteen typed checks compared the literal cardinalities, normalization, asymptotic constants and finite examples. The four pinned host modules were rebuilt and independently replayed. Only the open host declaration carried its existing `sorryAx` in the comparison audit.

From the pinned Formal Conjectures checkout, run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722SteinerGlobalOverlap`. This rebuilds the imported notebook sources and replays their compiled modules by exact name.
