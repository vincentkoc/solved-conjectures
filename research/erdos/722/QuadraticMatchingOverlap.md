# Steiner systems with small intersection under every relabelling

For \(d\ge5\), write \(q=4^d\), \(v=q^2+1\), and
\[
  \theta_d=\frac{4096d}{q^2}
       =\frac{4096}{\log 16}\,\frac{\log(v-1)}{v-1}.
\]
There is a family of at least \(2^{d(v-1)}\) Steiner systems \(S(3,5,v)\) on the same labelled point set. For every two distinct members \(H,K\) and every permutation \(g\) of the points,
\[
  |H\cap gK| < \theta_d\,|H|,\qquad |H|=\binom v3/10 .
\]
Thus the members are pairwise nonisomorphic. Each satisfies the pinned host predicate \(\mathrm{IsBlockDesign}\;3\;5\). Erdős 722 asks for eventual existence at all admissible orders and all fixed strengths and block sizes. This family covers the displayed orders at strength three and block size five. [Family theorem](Erdos722QuadraticMatchingPacking.lean) · [Exact threshold and limits](Erdos722QuadraticOverlapScale.lean) · [Canonical host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

At \(d=5\) the family has at least \(2^{5,242,880}\) members on 1,048,577 points. Each has 19,215,358,410,096,640 blocks. The cutoff is \(5/256\), so every pair shares at most 375,299,968,947,199 blocks under each point relabelling.

The earlier cubic construction and this quadratic construction both apply at \(v=4^{6j}+1\). For every \(j\ge4\), the new cutoff at \(d=3j\) is at most half the cubic cutoff at \(d=2j\). The family-size exponents are respectively \(3j(v-1)\) and \(2j(v-1)\). This compares certified bounds on the same point set. [Common-order inequality](Erdos722CommonTowerComparison.lean) · [Cubic packing](CubicSublinePacking.md)

## Counting disjoint local blocks

Let \(H\) be a \(t\)-\((v,k,1)\) design, let \(X\) embed in its point set, and let \(D\) consist of pairwise disjoint \(k\)-subsets of \(X\). Suppose \(t\le k\le s\) and \(k|D|+s\le |X|\). Under a uniform permutation of \(X\), the probability that every image of a block in \(D\) belongs to \(H\) is at most
\[
 \binom{s-t}{k-t}^{-|D|}.
\]
After exposing earlier hits, permutations of the unused source points preserve those hits and act transitively on the remaining \(k\)-subsets. Counting their \(t\)-subsets bounds the proportion of candidate images that are target blocks. Applying this bound one block at a time and summing over submatchings bounds the moment of the number of hits. The counting argument accommodates dependence between blocks within a carrier. [Conditional counts](Erdos722ConditionalSubsetCounts.lean) · [Joint hits](Erdos722MatchingExposure.lean) · [Moment](Erdos722MatchingProbabilityMoment.lean)

The field tower \(\mathbb F_4\subseteq\mathbb F_q\subseteq\mathbb F_{q^2}\) provides \(J=q(q^2+1)\) carriers of size \(q+1\) and a local \(S(3,5,q+1)\). Colour its five-point blocks so that intersecting blocks have different colours. Split each colour into two matchings of at most \(u=\lfloor q/8\rfloor\) blocks, leaving at least \(s=\lfloor q/4\rfloor\) unused points. The replication bound gives at most \(q^2\) colours after splitting. A random refinement chooses its point permutations independently across carriers. If the total intersection is large, one colour contributes at least \(L=32dq^2\) hits. Its moment factor satisfies
\[
 \left(1+\binom{s-3}{2}^{-1}\right)^{uJ}\le 2^{64q^2}.
\]
Summing over the colours and all \(v!\) relabellings gives the volume bound used to select the family. [Replication](Erdos722LocalPointReplication.lean) · [Matching partition](Erdos722TrimmedMatchingPartition.lean) · [Tail estimate](Erdos722PartitionTail.lean) · [Selection](Erdos722OrbitTailPacking.lean) · [Numerical bounds](Erdos722QuadraticMatchingBudget.lean)

## Sources and verification

Witt's spherical geometries supply the carrier and local designs. The selection argument uses the classical maximal-packing method of Gilbert. The comparison with the earlier cubic notebook bound uses the additional disjoint-block estimate proved here. Classical finite intersection spectra concern specified small designs and counts of common blocks. Historical priority for the quantitative packing estimate is unestablished. [Subline construction](../Erdos722ProjectiveSublines.lean) · [Spherical geometries](https://doi.org/10.1007/s10623-026-01888-w) · [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) · [Intersections among Steiner systems](https://doi.org/10.1016/0097-3165%2874%2990054-5)

A finite check used the subfields of orders 4 and 16 in \(\mathbb F_{256}\). The 68 local blocks cover all 680 triples once, and the 4,112 carriers cover all 2,796,160 triples once. There are 816 ordered disjoint local block pairs. The probability of two hits under a uniform local permutation is \(1/6006\), and the conditional probability of the second is \(1/66\).

The live DeepMind host PR, large-systems PR and small-parameter automorphism issue were checked alongside Left to Solve and Open Math Agents on 29 November 2026. Left to Solve listed the three reductions R1.H2, R1.H3 and R1.H4 for this target. The matching-moment packing estimate has different quantifiers. [Host PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large Steiner systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Automorphism issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Left to Solve](https://lefttosolve.com/api/solved) · [Open Math Agents reductions](https://github.com/lefttosolve2/open-math-agents/pull/17505)

All 41 notebook modules in the dependency closure were rebuilt and independently kernel-replayed. Each of the 16 new objects matched its development build. Four pinned host modules were replayed separately. Eight typed scope checks include the first order and the shared-order comparison. The 42 new public declarations and five audited dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following command.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722CommonTowerComparison
```
