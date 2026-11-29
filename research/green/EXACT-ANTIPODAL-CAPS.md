# Exact missing differences in typical binary bases

Fix \(K\) and choose an ordered tuple of \(K\) binary bases in dimension \(n\). Put a closed Hamming ball of radius \(R\) at any centre in each basis and let \(C\) be their common complement. For all sufficiently large \(n\), all but a fraction \(2^{-\lfloor n/8\rfloor}\) of basis tuples satisfy the following conclusions simultaneously for all centres, all \(R\le\lfloor n/2\rfloor+\lfloor n/Q_K\rfloor\), and every further erasure set \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). The integer \(Q_K\) is explicit. [Uniform theorem](exact-antipodal-caps/Green53ExactMedianDifferences.lean) · [Radius scale](exact-antipodal-caps/Green53TypicalExactCapTests.lean)

Set \(h=\max(2(R+1)-n,0)\). A shift \(y\) belongs to \((C\setminus T)+(C\setminus T)\) exactly when its coordinate word in every basis has at least \(h\) zeros. Each permitted shift has at least \(2^{\lfloor n/4\rfloor}\) ordered representations before the further erasures. The excluded caps in the \(K\) different bases are disjoint, so the exact number of missing shifts is
\[
K\sum_{j=0}^{h-1}\binom nj .
\]
At the median this is \(K\) for odd \(n\), and \(K(n+1)\) for even \(n\). Below the median it is zero. [Sumset criterion](exact-antipodal-caps/Green53AntipodalCapSumset.lean) · [Disjoint caps and exact count](exact-antipodal-caps/Green53DisjointAntipodalCaps.lean) · [Median specializations](exact-antipodal-caps/Green53MedianCapCardinality.lean)

For \(K\ge1\) and \(R<n\) in this range, the surviving sumset contains a linear subspace of codimension at most \(Kh\). Every nonempty affine subspace it contains has codimension at least \(h\). For the first bound one sets \(h\) coordinates to zero in each basis. For the second, an affine subspace of codimension \(d\) contains a point within distance \(d\) of any specified word in any one basis. [Affine dimension bounds](exact-antipodal-caps/Green53CapAffineWindows.lean)

For a shift with \(z\) zero bits, the largest possible value of the smaller endpoint distance is \(\lfloor(n+z)/2\rfloor\). Adjacent pairs with both shifts equal to one supply one mismatch at each endpoint. On the remaining coordinates both endpoints can disagree with the centre at every unchanged bit, and the changed bits split evenly. This realizes the exact one-basis optimum by fixing at most \(2z+1\) additional coordinates outside the original parity constraints. The previous simultaneous counting argument handles all other bases. Repeated bases can fail the individual-cap sufficiency test already in dimension three. [Optimal pins](exact-antipodal-caps/Green53OptimalShiftPins.lean) · [Repeated-basis example](exact-antipodal-caps/Green53RepeatedBasisCapExample.lean) · [Earlier sharp submedian theorem](CENTRAL-HAMMING-BALL-DIFFERENCES.md)

Single-basis Hamming-ball intersection counts are classical. Jaber and Kumar prove results about arbitrary bases in Green's three-colour setting. This calculation concerns the common complement of a fixed number of balls in typical bases and leaves Green's unrestricted partition question open. [Hamming intersection volumes](https://pmc.ncbi.nlm.nih.gov/articles/PMC10670042/) · [Jaber and Kumar](https://arxiv.org/abs/2606.07918) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

The finite checks covered 3,064 one-basis shift and radius tests and 43,680 shift tests with two repeated bases.

The independent qualification covered 61 notebook sources, including 18 new modules and 40 new named declarations. The 63 kernel checks include 37 previously verified modules. All 186 axiom reports used only the standard axioms.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53ExactMedianDifferences
~~~
