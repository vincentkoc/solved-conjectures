# Retractions onto shortest odd circuits for Green 51

Let $D$ be a set of directions in a finite binary vector space $G$. Suppose $|D|-\dim\langle D\rangle\le 3$, and let $C\subseteq D$ be any shortest odd subset whose sum is zero. Write $|C|=2k+1$. There is a linear retraction $r:G\to\langle C\rangle$ that fixes $\langle C\rangle$ pointwise and sends every element of $D$ into $C$. Consequently
$$
\max_{A\subseteq G,\ (A+A)\cap D=\varnothing}\frac{|A|}{|G|}
=\frac12-\frac{\binom{2k}{k}}{2\cdot 4^k}.
$$
The formula includes $k=0$, when $0\in D$ forces $A=\varnothing$. In graph terms the Cayley graph on $G$ retracts onto the folded cube on $\langle C\rangle$. [Retraction](retractions/Green51DirectionRetraction.lean) · [Attained maximum](retractions/Green51DirectionDensity.lean)

The rank bound is sharp. In $\mathbb F_2^3$ take all seven nonzero directions and a triangle in one coordinate plane. The graph on the eight vertices is complete. Its independent sets have size at most one, whereas the triangle directions give a complete graph on four vertices with independence ratio $1/4$. In this example even an arbitrary vertex map that carries edges to edges is impossible. [Fano certificate](retractions/Green51RetractionBoundary.lean)

## Proof

Symmetric difference with $C$ interchanges even and odd relations. There are at most eight relations altogether, so two even relations $T,U$ generate all the even ones. Give each direction the two bits recording membership in $T$ and $U$. Write $a_s,b_s$ for the numbers of directions with signature $s$ inside and outside $C$. For two distinct nonzero signatures $s,t$, the elements of these two types form an even relation $R$. Shortestness of $C$ gives $|C|\le |C\mathbin{\triangle}R|$, hence $a_s+a_t\le b_s+b_t$. [Relation space](retractions/Green51ShortRelationCode.lean) · [Rank bound](retractions/Green51BinaryRelationTests.lean) · [Capacity inequality](retractions/Green51DirectionCapacity.lean)

These three inequalities let us assign every outside direction to a member of $C$ so that the signatures in each fibre sum to zero, counting its member of $C$. At most one nonzero signature is in short supply outside $C$. Each missing copy of that signature can be replaced by one copy of each other nonzero signature. Any leftover outside signatures sum to zero and can go into one fibre. Mapping a direction to its fibre's member of $C$ preserves $T$, $U$ and $C$, hence every linear relation. Extend this assignment linearly to $G$. [Packing](retractions/Green51SignaturePacking.lean) · [Assignment](retractions/Green51RelationAssignment.lean) · [Linear extension](retractions/Green51DirectionRelations.lean)

For the lower bound on density, send the circuit to the all-ones vector and its one-coordinate changes in $\mathbb F_2^{2k}$. The Hamming ball of radius $k-1$ avoids those differences. Pulling back a suitable translate attains at least the ball's density. Restriction to cosets of the circuit span gives the reverse bound from the folded-cube independence theorem. [Ball construction](retractions/Green51CircuitBall.lean) · [Folded-cube bound](Green51Hyperplane.lean)

## Cuts and cosets

There are $2k+1$ linear functionals. For each $d\in D$, exactly one of them vanishes at $d$. Conversely every functional vanishes somewhere on $C$, since the sum of an odd number of ones is one. Thus the smallest possible worst-direction miss probability of a random parity cut is $1/(2k+1)$. The same value for arbitrary random vertex cuts follows from the earlier conversion to parity cuts. [Cut family](retractions/Green51RetractionCuts.lean) · [Conversion of vertex cuts](FRACTIONAL-CUT-COVERS.md)

If $0\notin D$, two linear functionals have no common zero on $D$ under the same rank bound. In the odd-circuit case, choose their exceptional circuit members to be distinct. In the bipartite case one functional suffices. For nonempty $A\subseteq\mathbb F_2^n$, apply this to $D=(A+A)^c$. Then the pinned maximum affine coset dimension in $A+A$ is at least $n-2$ whenever $|D|\le\dim\langle D\rangle+3$. [Two-coordinate map and original maximum](retractions/Green51RetractionKernel.lean)

## Prior work and scope

Mančinska, Pivotto, Roberson and Royle prove that a cubelike graph of odd girth $g$ contains the folded cube on a shortest odd cycle in Lemma 4.5. The retraction here also follows from Seymour's max-flow min-cut theorem. Represent a basis of the binary relations by the rows of a matrix, with columns $v_d$, and append a distinguished column $w=\sum_d v_d$. The smallest cut containing $w$ has $g$ other columns, since the relevant row-space elements are exactly the odd relations. The augmented matrix has rank at most three and hence has no dual Fano minor. Seymour gives $g$ disjoint sets of original columns summing to $w$. Each meets $C$ once by parity and $|C|=g$. The remaining columns sum to zero and may join any set. These sets give the same retraction. The Lean proof above gives the packing directly. [Cubelike graph cores, Lemma 4.5](https://arxiv.org/pdf/1808.02051) · [Seymour's theorem](https://doi.org/10.1016/0095-8956(77)90031-4)

Green's general extremal function remains open. Kohlmeyer and Kruer proved the near-half-density statement, formalized by Faldor and recorded upstream. The results here concern exact finite densities and cuts for prescribed directions with at most three independent relations. [Upstream near-half result](https://github.com/google-deepmind/formal-conjectures/pull/8410) · [Pinned-port proof](https://github.com/lefttosolve2/open-math-agents/pull/5448)

## Replay

In the pinned Formal Conjectures Lake environment, run the notebook's focused check with these four roots.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" \
  Green51DirectionDensity Green51RetractionBoundary \
  Green51RetractionCuts Green51RetractionKernel
```
