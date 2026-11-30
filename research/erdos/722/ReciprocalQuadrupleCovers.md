# A reciprocal cover of the binary Steiner quadruples

Let \(K=\mathbb F_q\), \(q=2^d\), \(d\ge1\). On the **same** \(q\) points take the affine Steiner quadruple system \(D_\infty\) and its pullbacks \(D_t\) under \(x\mapsto(x-t)^{-1}\) for every \(t\in K\), with \(0^{-1}=0\). These \(q+1\) indexed systems cover every four-set. They are pairwise distinct for \(q\ge8\). The construction is proved on the host's labelled type \(\mathrm{Fin}(2^d)\), using its exact \(\mathrm{IsBlockDesign}\;3\;4\) predicate. [Labelled cover](Erdos722FoldedPowerOfTwoCovers.lean) · [Construction](Erdos722FoldedReciprocalCharts.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## Which systems contain a given four-set?

For \(B=\{a,b,c,d'\}\), write \(s_1\) for the sum of the four elements and \(s_2\) for the sum of their six pairwise products. The projective puncture partition supplies exactly one label outside \(B\), counting \(\infty\) as outside. A label \(t\in B\) contributes exactly when \(t\,s_1=s_2\). This gives the entire multiplicity law. [External label](Erdos722FoldedReciprocalCharts.lean) · [Internal labels](Erdos722InternalQuartetLabels.lean) · [Exact formula](Erdos722FoldedQuartetMultiplicity.lean)

| Condition | Number of labels |
| --- | ---: |
| \(s_1\ne0,\;s_2/s_1\in B\) | 2 |
| \(s_1=s_2=0\) | 5 |
| All other quartets | 1 |

Fivefold blocks occur exactly in even extension degree. They are \(a+u\{0,1,z,1+z\}\), with \(u\ne0\) and \(z^2+z+1=0\). Their labels are \(\{\infty\}\cup B\). Either primitive cube root reconstructs the same block from any two of its points, so the fivefold blocks themselves form an \(S(2,4,q)\). [Line criterion](Erdos722AffineQuarticLines.lean) · [Divisibility criterion](Erdos722FoldedFiniteFields.lean) · [Reconstruction and line design](Erdos722FoldedLineCounts.lean)

## Exact pair intersections

| Pair of distinct labels | Odd \(d\) | Even \(d\) |
| --- | ---: | ---: |
| \(\infty,t\) | \(0\) | \((q-1)/3\) |
| Finite \(s,t\) | \((q-2)/3\) | \((q-1)/3\) |

Affine changes of coordinates carry any ordered pair of distinct finite labels to any other. Counting finite-label pairs at each quartet gives the second row. The first row follows by counting fivefold lines through the specified pole. At \(q=2\) every row is empty. At \(q=4\) every row consists of the whole point set. At \(q=8\) each finite pair meets in two blocks, while the affine row is disjoint from every finite row. [Affine transport](Erdos722FoldedAffineTransport.lean) · [Double count](Erdos722FoldedPairIntersections.lean) · [Pair profiles and distinctness](Erdos722FoldedExactIntersectionProfile.lean)

If \(n_i\) counts quartets of multiplicity \(i\), then \(n_1+n_2+n_5=\binom q4\) and \(n_1+2n_2+5n_5=(q+1)\binom q3/4\). In even degree \(6n_5=\binom q2\), and in odd degree \(n_5=0\). [Histogram](Erdos722FoldedMultiplicityCounts.lean) · [Block counts](Erdos722FoldedBlockCounts.lean)

## Prior constructions and scope

Li, Meidl, Polujan, Pott, Riera and Stănică describe the vanishing flats of the inverse permutation in Theorem III.3. Their result already identifies the affine-versus-inverse intersection in even degree. The calculation here follows all finite translated-inverse rows simultaneously, giving the common-set multiplicity law, finite-versus-finite intersection size and canonical labelled cover. Historical priority for these formulas is unestablished. [*Vanishing Flats*](https://faculty.nps.edu/pstanica/research/2020IEE_Vanishing_flats.pdf)

The external-label lemma uses the notebook's binary projective puncture partition. Trung studies extensions of point-missing designs to five-point blocks, and Bierbrauer describes Alltop's odd-degree projective designs. Those constructions concern the extended point set. Here the ground set for every complete quadruple system is the original field. The result specializes rank three and block size four in Erdős 722. [Puncture partition](Erdos722PuncturedQuadruplePartition.lean) · [Trung](https://link.springer.com/article/10.1007/s10623-023-01206-8) · [Bierbrauer, §1.1](https://combinatorialpress.com/article/jcmcc/Volume%20036/vol-036-paper%203.pdf)


## Verification

Lean 4.33.1 with the [pinned mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) kernel-replayed 25 notebook modules across 29 direct imports. Clean compilation reproduced all 13 new objects byte for byte. The independent audit checked 65 new declarations, fifteen prerequisites and the pinned host statement. Fifteen typed examples verify the host predicate, the cover and its multiplicities, pair intersections and the small orders. The new proofs use only propext, Classical.choice and Quot.sound. Only the separately inspected upstream existence statement has its placeholder axiom. The build checked 282 host sources and their qualified objects at the [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/f606af160664c5a10952e9a957b100a1cd45bbeb).
