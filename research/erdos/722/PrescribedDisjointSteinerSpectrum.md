# Prescribed labels and disjoint common Steiner blocks

Fix any two Steiner systems $D,K$ of type $S(t,k,v)$ with $t\ge1$ and $k>2t$. There is an explicit constant $C(t,k)$ such that if $4k\le v$ and $C(t,k)(j+1)^t<v$, some point permutation sends $D$ to a design with exactly $j$ blocks in common with $K$. Those common blocks are pairwise disjoint. Both designs are prescribed in advance. Thus every sufficiently large order carrying the designs admits an initial interval of intersection sizes of order $v^{1/t}$. [Interval theorem](Erdos722DisjointIntersectionInterval.lean) · [Explicit constant](Erdos722MatchingIntervalCost.lean)

Witt's subline construction gives a concrete infinite family. For every $d\ge0$, put $v=7^{3d+18}+1$. There exists an $S(3,8,v)$, and **every pair** of such systems realizes every intersection size $0\le j<7^d$ by pairwise disjoint blocks. This is a growing interval for each fixed pair of designs on each of the listed orders. [Eight-point specialization](Erdos722EightPointDisjointSpectrum.lean) · [Subline construction](../Erdos722ProjectiveSublines.lean)

## Completing a partial point labelling

Fix an injection on a prescribed $m$-point set $U$. A block of $D$ contained in $U$ has a fixed image. Choose a uniform full permutation extending the injection. When $2m\le v$ and $4k\le v$, the probability of an additional common block is at most
$$
 \frac{4^k k!}{v}\left(t+\binom mt\right).
$$
Whenever this quantity is less than one, a completion exists whose common blocks are exactly the forced ones. This permits arbitrary prescribed overlap patterns on $U$. [Finite counting bound](Erdos722PrescribedPackingBound.lean) · [Injective labelling](Erdos722PartialPointLabelling.lean)

For a source block $B$, an extension of the prescribed point map has to send $B\setminus U$ to a subset of the $v-m$ remaining points. All subsets of its size are equally frequent under the conditioning. If $a=|B\cap U|<t$, the flag counts bound the number of possible source and target blocks through a prescribed $a$-set by $v^{t-a}$ each. Summing a fixed low rank $a$ costs at most $4^k k!/v$ because $k>2t$. For $a\ge t$, the fixed labels specify the only possible target block. At most $\binom mt$ source blocks have such a trace, since each $t$-subset belongs to a unique block. [Extension counts](Erdos722PointExtensionCounts.lean) · [Rank bounds](Erdos722PointExtensionRanks.lean) · [Incidence](Erdos722PrescribedPointIncidence.lean)

For example, partition nine points into three triples and prescribe the identity on all points of one triple. Of the $6!=720$ completions, 648 have exactly that one common triple and 72 have all three. This enumeration illustrates which common blocks the fixed labels force. The general sufficient numerical bound becomes useful at larger orders.

## Constructing the common matching

Starting from a point set $U$, avoid $U$ and all points of each source block that already meets $U$ in at least $t$ places. This excludes at most $m+k\binom mt$ points. One more source block disjoint from them can be added without inducing any unintended block on the enlarged set. Choose a new target block away from the previously matched points and extend the label map. Iteration gives an induced matching on the source and its image in the target. Completing the partial labelling then excludes all further common blocks. [Clean extension](Erdos722CleanBlockExtension.lean) · [Aligned induced matching](Erdos722AlignedInducedMatching.lean)

Writing $P=4^kk!$ and $B=P\binom kt$, the proof uses $C(t,k)=2k+B(k+k^{t+1})+P(t+k^t)$. For $(t,k)=(3,8)$ this gives $608650427105296<7^{18}$. The earlier critical Poisson theorem treated $k=2t$ and realized every fixed initial interval eventually. The present construction applies above that critical size, with partial point prescriptions and an explicit growing interval. Classical work of Teirlinck and Alon treats packing prescribed designs. Kramer and Mesner studied intersection counts of particular Steiner systems. The contribution here is the quantified partial-labelling and disjoint-intersection result in the notebook. [Critical Poisson theorem](CriticalSteinerOverlap.md) · [Alon, *Packing of partial designs*](https://web.math.princeton.edu/~nalon/PDFS/design.pdf) · [Intersections among Steiner systems](https://www.sciencedirect.com/science/article/pii/0097316574900545)

The pinned Erdős 722 predicate asks for existence at every sufficiently large admissible order. The general intersection theorem assumes the two designs. The eight-point specialization supplies actual designs at the stated orders. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

The LTS solved index contained three steps in the existing divisibility reduction. The DeepMind hypergraph-predicate PR and the OMA steps use the parent existence question. The notebook's earlier critical-regime overlap result and the published packing results above give the closest comparisons found in the target search. [Predicate PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/17505) · [Solved step H3](https://github.com/lefttosolve2/open-math-agents/pull/35931) · [LTS target](https://lefttosolve.com/p/Erdos722.erdos_722)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 47 notebook modules used here. The 13 new modules expose 36 declarations. The axiom audit checked all 36, four earlier inputs, and seven fixtures comparing the literal intersection, prescribed-point count and host existence predicate. Each new declaration depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. [Notebook replay command](../../README.md#replay)
