# Independent domination in isolate-free split graphs

Let $G$ be a finite simple graph with a clique $C$ whose complement is independent. Assume $\delta(G)>0$, and write $d=\Delta(G)$ for the **actual** maximum degree, $n=|V(G)|$ and $i=i(G)$ for the original independent domination number. Put $B(d)=\lfloor(d+2)^2/4\rfloor$. The triples realized on the labelled vertex set $\mathrm{Fin}\,n$ are exactly
$$
d>0,\qquad d+1\le n\le B(d),\qquad i=n-d.
$$
The lower degree condition rules out isolated vertices. Every vertex outside the clique has a neighbor in it, so these hypotheses already connect the graph. At $d=1$ the only order is two. [Full spectrum and labelled realization](SplitDominationSpectrum.lean) · [Original invariant](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean)

An independent dominating set meeting $C$ contains exactly one clique vertex $v$ and all vertices outside its open neighborhood. A set disjoint from $C$ must contain the whole independent part. Comparing the two possibilities gives $i=n-d$. With $k=|C|$, each clique vertex has at most $r=d+1-k$ neighbors outside, and every outside vertex needs at least one. Thus $n\le k(r+1)\le B(d)$. Conversely, take a clique of size $\lfloor d/2\rfloor+1$ for $d\ge2$ and attach $n-k$ pendant vertices in successive blocks of size $\lceil d/2\rceil$. The given interval ensures the first block is full and all vertices fit, giving exact maximum degree $d$. [Dominating sets](SplitDominationSets.lean) · [Number formula](SplitDominationNumber.lean) · [Capacity](SplitDominationCapacity.lean) · [Allocation](SplitDominationAllocations.lean)

For any choice of one adjacent parent in $C$ for each outside vertex, write $O_c$ for the outside neighbors of $c$ and $P_c$ for the vertices choosing $c$. The difference from maximum order is the sum of three nonnegative integers:
$$
B(d)-n=B(d)-k(r+1)+\sum_{c\in C}(r-|O_c|)+\sum_{c\in C}|O_c\setminus P_c|.
$$
These terms measure the loss from the clique size, the unused degree at clique vertices, and the edges beyond one parent per outside vertex. Each of the two cross-multiplied upstream inequalities has exact slack $4d(B(d)-n)$ on this class. [Defect identity](SplitDominationDefect.lean) · [Even and odd slack](SplitDominationSlack.lean)

Cho, Choi and Park proposed the general inequality. Cho, Kim, Kim and Oum proved it for all isolate-free graphs with a positive upper bound on the maximum degree. Their Corollary 1.3 also characterizes equality when that bound is at least four. The merged OMA proofs address the two original parity statements. This notebook computes the intermediate orders, independent domination numbers and exact defects under the split hypothesis. [Original paper](https://arxiv.org/abs/2107.00295) · [Corollary 1.3](https://arxiv.org/html/2202.09594#S1) · [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/1488) · [OMA proof](https://github.com/lefttosolve2/open-math-agents/pull/3686)

## Canonical comparison

Independent replay rebuilt the pinned original and eight notebook modules. Eleven object parts agreed byte for byte. The 14 embedded reports, 57 named declarations and four direct comparison reports used only standard axioms. The comparison checks the original infimum and both of its parity-specific expressions.

```lean
import SplitDominationSpectrum
import SplitDominationSlack

/-! The order spectrum and both excesses evaluated on the original graph invariant. -/

set_option pp.fullNames true

open Finset SimpleGraph Arxiv.«2107.00295».SplitSpectrum

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.indepDominationNumber=sInf {n | ∃ D : Finset V,G.IsNIndepDominatingSet n D} := rfl

example (d n i : ℕ) :
    Occurs d n i ↔ 0<d ∧ d+1 ≤ n ∧ n ≤ (d+2)^2/4 ∧ i=n-d := all_orders d n i

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Finset V} (h : Partition G C) (hIso : 0 < G.minDegree)
    (he : Even G.maxDegree) :
    (G.maxDegree+2)^2*G.indepDominationNumber+
      4*G.maxDegree*((G.maxDegree+2)^2/4-Fintype.card V)=(G.maxDegree^2+4)*Fintype.card V :=
  even_original_slack h hIso he

example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {C : Finset V} (h : Partition G C) (hIso : 0 < G.minDegree)
    (ho : Odd G.maxDegree) :
    (G.maxDegree+1)*(G.maxDegree+3)*G.indepDominationNumber+
      4*G.maxDegree*((G.maxDegree+2)^2/4-Fintype.card V)=(G.maxDegree^2+3)*Fintype.card V :=
  odd_original_slack h hIso ho

#print axioms Arxiv.«2107.00295».SplitSpectrum.all_orders
#print axioms Arxiv.«2107.00295».SplitSpectrum.even_original_slack
#print axioms Arxiv.«2107.00295».SplitSpectrum.odd_original_slack
#print axioms Arxiv.«2107.00295».SplitSpectrum.defect_identity
```
