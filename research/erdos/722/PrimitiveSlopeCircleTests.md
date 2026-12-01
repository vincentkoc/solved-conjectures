# Recognizing binary subline embeddings with two scalar graphs

Put \(q=2^d\) with \(d\ge2\). Start with the classical sublines over the order-\(q\) subfield of \(\mathbf F_{q^2}\). Their point set is the projective line of order \(q^2\). The resulting \(S(3,q+1,q^2+1)\) has \(q(q^2+1)\) blocks. At each prescribed point \(t\) choose \(2q+3\) blocks through \(t\). Add **any one** of the \(q^2(q-1)\) blocks avoiding \(t\). An injection preserves every source block if and only if it preserves these \(2q+4\) distinct blocks. The choice at \(t\) works for every binary target projective line equipped with any scalar subfield. [Prescribed tests](Erdos722PrescribedPrimitiveCircles.lean) · [Projective transport](Erdos722PrimitiveGraphCharts.lean)

The source and target can both be given the literal finite point labels in the pinned predicate. For every \(d\ge2\) and positive multiple \(n\) of \(d\), Lean constructs a source design on \(\operatorname{Fin}(q^2+1)\), a target design on \(\operatorname{Fin}(2^n+1)\), and a subset of \(2q+4\) source blocks recognizing all block-preserving injections. Both designs have the canonical predicate \(\mathrm{IsBlockDesign}\,3\,(q+1)\). These are specific classical subline designs. The general eventual existence problem allows arbitrary fixed \(r,k\) and all sufficiently large admissible orders. [Finite labelled theorem](Erdos722FinPrimitiveRecognition.lean) · [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## The tests and their counts

Identify the affine source with the scalar plane over \(\mathbf F_q\) and put \(t\) at infinity. Choose all \(q\) rows, all \(q\) columns, the main diagonal, its translate \(y=x+1\), and the graph \(y=ax\) of a primitive scalar. Complete each line by adjoining the pole. The rows, columns and main diagonal express any passing injection in coordinates using one scalar bijection \(e\) normalized at zero and one. Straightness of each extra graph determines its interpolation from its values at zero and one. In characteristic two this gives
\[
e(x+1)=e(x)+1,\qquad e(ax)=e(a)e(x).
\]
Every nonzero scalar is a power of \(a\), so \(e\) preserves multiplication. For \(y\ne0\), use \(x+y=y(x/y+1)\) to recover addition. Thus passing the \(2q+3\) through-pole blocks is equivalent to preserving the whole pencil. [Scalar generators](Erdos722TwoScalarGraphGenerators.lean) · [Graph interpolation](Erdos722ScalarGraphInterpolation.lean) · [Distinct blocks](Erdos722ScalarGraphBlockCount.lean) · [Pencil equivalence](Erdos722PrimitiveSublinePencil.lean)

The semiaffine chart intertwines scalar homotheties and translations. These act transitively on the circles avoiding the pole in even order. Acceptance of the prescribed extra circle therefore propagates to every circle. Steinke describes the classical transitive family of conics in the derived affine plane. Artstein-Avidan and Slomka treat affine rigidity from restricted directions over real spaces. The finite-field argument here uses two specified individual graphs after fixing a grid. For \(q=4\) the notebook's separate ten-block result uses the rigidity of a normalized permutation of four scalars. [Circle propagation](Erdos722PrimitiveCirclePropagation.lean) · [Steinke, *Finite Möbius near-planes*, p. 2](https://ir.canterbury.ac.nz/server/api/core/bitstreams/6b12d8ad-34ca-496d-ad18-91d0f2b9431d/content#page=3) · [Artstein-Avidan and Slomka](https://arxiv.org/abs/1604.01762) · [Four-scalar case](TenCircleTests.md)

For a target of order \(2^n\) with its order-\(q\) scalar subfield, exactly
\[
\begin{cases}
(2^n+1)2^n(2^n-1)(2d),&2d\mid n,\\
0,&2d\nmid n
\end{cases}
\]
point injections pass. A target scalar field of different cardinality also gives zero. For permutations of the source itself, among those passing the \(2q+3\) through-pole tests, exactly the fraction \(2/(q^2-q)\) pass any one prescribed external circle. Every permutation passing the pencil tests that fails one external circle fails all of them. The exact fraction follows from the earlier one- and two-pencil counts and the two recognition equivalences. [Embedding count](Erdos722BinaryCircleEmbeddingCensus.lean) · [Permutation ratio](Erdos722QuadraticPencilAcceptance.lean) · [Combined family](Erdos722BinaryPrimitiveCircleFamily.lean)

At \(q=8\) this checks 20 of the 520 source blocks. There are 448 choices of the external circle, and \(1/28\) of the pencil-preserving permutations pass. At \(q=16\) the corresponding counts are 36 of 4,112, with 3,840 external choices and fraction \(1/120\). Historical priority and optimality of the test size are unestablished.

## Replay

From the pinned Formal Conjectures Lake environment, use the notebook's focused replay for `Erdos722FinPrimitiveRecognition`. The generated scope audit also compares the earlier four-scalar theorem. Lean 4.33.1 independently kernel-replayed 146 notebook modules with 196 direct imports. All 13 new objects reproduced their development hashes. The 15 typed fixtures and exact named axiom reports cover the 28 new declarations, 15 prior declarations, and the separately compared original host. The new declarations use only propext, Classical.choice and Quot.sound. The original general upstream statement retains its placeholder axiom.
