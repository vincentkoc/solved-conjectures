# Transversal edits and rigidity in Steiner quadruple systems

Let $d\ge3$. Put four points above each point of the binary affine space $\mathbb F_2^d$, fix the path matching, and choose an order-four Latin cube independently on each affine base quadruple. Each filling $a$ gives a Steiner system $D(a)$ on $4\cdot2^d$ points. Write $G(a)$ for its full point automorphism group. The distance $\delta(a,b)$ counts the labelled base quadruples on which the two Latin tables differ. A single edit replaces one entire table. The fibre blocks and the pair blocks are fixed by the construction. [Fixed-path construction](MarkedPointGroups.md) · [definition of distance](Erdos722FillingEditBound.lean)

**Starting at any filling with maximum group order $4^{d+1}$, the least full group order within $k$ edits is**
\[
  \min_{\delta(a,b)\le k}|G(b)|=4^{\max(d+1-3k,0)}.
\]
The nearest rigid filling is at distance exactly $\lceil(d+1)/3\rceil$. Each extremizer lies on the original labelled carrier and has binary incidence rank $4\cdot2^d-d-1$. The distance uses the chosen labelling even though the automorphisms range over every permutation of the points. [All budgets and all maximizers](Erdos722MinimumGroupAtEditBudget.lean) · [first rigid filling and exact design predicate](Erdos722SteinerRigidityDistance.lean)

| Points | Minimum orders for consecutive budgets starting at zero |
| ---: | --- |
| 32 | 256, 4, 1 |
| 64 | 1,024, 16, 1 |
| 128 | 4,096, 64, 1 |
| 256 | 16,384, 256, 4, 1 |

## Why the bound is sharp

For any two fillings, observe a point automorphism of the first on three fibres above each changed quadruple. Each observed shift takes four values. The Latin property forces a motion with three zero shifts to have zero fourth shift there. It therefore preserves the second filling as well. Counting the kernel and image gives $|G(a)|\le64^{\delta(a,b)}|G(b)|$. Interchanging the fillings gives the reverse comparison. [Group-order inequality](Erdos722FillingEditBound.lean)

For the converse, take the zero-sum Latin table in the four-element fibre. An explicit replacement table shares only the zero translation with that table. Lean checks its Latin property and all 63 nonzero candidate input directions. If the edited quadruples avoid a common base point, the untouched quadruples through that point force every surviving motion to be affine. Each edited quadruple then kills the motion on all four of its vertices. [Replacement table](Erdos722SeparatingLatinCube.lean) · [motions after replacement](Erdos722ReplacedTransversalMotions.lean)

Arrange the $d+1$ points of an affine basis in cyclic order. Take consecutive triples, wrapping the last triple as needed, and complete each triple to its affine quadruple. Their union has at most $d+1+\lceil(d+1)/3\rceil<2^d$ points, so there is a common exterior point even at $d=3$. The first $k$ replacements kill at least the first $\min(3k,d+1)$ basis values. Each other basis value has four choices. The resulting upper bound agrees with the kernel lower bound. Every maximum filling has a fibre coordinate system and block offsets in which these replacements apply. [Cover and its prefixes](Erdos722AffineTripleCover.lean) · [transport to arbitrary maximum fillings](Erdos722FillingEditGauges.lean) · [maximum-group classification](MaximalSteinerPointGroups.md)

## Scope and verification

Zinoviev and Zinoviev supply the four-fibre construction. Krotov and Potapov classify the underlying order-four quasigroups. The previous notebook work gives the fixed-path point groups and classifies the maximizers. The result here computes the distance-dependent minimum across labelled fillings. The pinned Erdős statement asks for every $1\le r<k$ at every sufficiently large admissible order. Keevash proved that general existence statement. Here $r=3$, $k=4$ and the orders are $4\cdot 2^d$. Historical priority for the edit formula is unestablished. [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [order-four quasigroups](https://doi.org/10.1137/070697331) · [pinned Erdős statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665)

The DeepMind issue on $S(6,7,23)$ treats a different parameter set. The Left to Solve target and the Open Math Agents records concern the general existence problem. Searches of the trackers found no matching result about transversal edit distance. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents record](https://github.com/lefttosolve2/open-math-agents/pull/17505)

A separate enumeration tested all 65,536 fibre translations of the eight-point base at each of the first four budgets. Their stabilizer orders were 256, 4, 1 and 1. The direct Lean audit checked 19 comparisons with the original statement, its block sizes and unique triple extensions, the unrestricted point group, the incidence rank and the numerical minima. Of 34 new public declarations, one is axiom-free. The others use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The freshly compiled objects of all seven new modules agreed byte for byte with the development build. The complete notebook closure has 168 modules. From the pinned Lean 4.33.1 Lake environment, replay `Erdos722MinimumGroupAtEditBudget` with the [notebook runner](../../../scripts/replay-research).
