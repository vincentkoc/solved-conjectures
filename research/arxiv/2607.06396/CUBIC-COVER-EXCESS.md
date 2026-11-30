# Short cubic cycle covers and their edge multiplicities

Let $G$ be a finite simple cubic graph on $n$ vertices with $m$ edges. A cycle family is the multiset in the pinned Alon–Tarsi statement, and $L$ is its total length. The following equivalence holds for the original rational threshold $7m/5$.

* There exists a cover with $L\le 7m/5$ in which every edge is covered at most twice.
* There exists a cycle double cover containing an edge-disjoint subfamily that meets at least $9n/10$ vertices.

The second condition therefore suffices for the original conclusion. In a cubic graph such a subfamily consists of vertex-disjoint cycles: at a used vertex the total incident load is even and positive, and edge-disjointness bounds it by three. Its vertex count equals its total length. For a general finite simple graph the corresponding threshold is a subfamily of total length at least $3m/5$. The unrestricted Alon–Tarsi conjecture allows edges to occur three or more times. The existence of the double cover with the stated subfamily is also open in general. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.06396/AlonTarsi.lean) · [Source conjecture](https://arxiv.org/abs/2607.06396) · [Lean equivalence](AlonTarsiCompletion.lean)

## A bound for every candidate

Write $\mu_e$ for the number of cycles of a cover containing $e$, counting repeated members. For $t\ge1$ let $H_t$ consist of all **vertices** incident with an edge for which $\mu_e\ge 2+t$. Every cubic cover satisfies
$$2n+t|H_t|\le L.$$
In particular every possible witness to the original inequality has $10t|H_t|\le n$, including witnesses with some edges covered more than twice. More generally take any nonnegative integer demand $w(v)$ for each vertex. If each vertex with $w(v)>0$ sees an edge covered at least $2+w(v)$ times, then $2n+\sum_v w(v)\le L$. This permits different thresholds at different vertices. [Variable demands](AlonTarsiCubicExcess.lean) · [Original threshold](AlonTarsiCompletion.lean)

The incident load at every cubic vertex is even and at least four. For each edge $e$ at $v$, every cycle using $e$ supplies at least two incidences at $v$. Summing the resulting lower bounds counts each edge load at its two distinct endpoints. An edge of load at least three forces at least two vertices above the minimum, so any cover with $L\le 2n+1$ can be completed to a double cover. In every finite simple graph a given cover extends by addition to a double cover exactly when its maximum edge load is at most two. The extra cycles partition the singly covered edges, which have even degree at every vertex. Conversely one can remove an edge-disjoint subfamily of a double cover and keep every edge covered. The two total lengths add to $2m$. [Edge loads](AlonTarsiCoverLoad.lean) · [Completion and removal](AlonTarsiCompletion.lean)

## Prior work and upstream checks

Hägglund and Markström give the removal principle in Lemma 2.1 and the cubic $k=0,1$ completion, with a 2-regular subgraph of length $n-k$, in Lemma 2.2. Karabáš, Máčajová, Nedela and Škoviera also prove the small-excess conclusion in Theorem 4.1. The equivalence and vertex bounds above use these classical incidence and removal ideas. [Hägglund–Markström](https://arxiv.org/pdf/1306.3088#page=2) · [Karabáš et al.](https://doi.org/10.1016/j.procs.2025.10.293)

The pinned source credits Alon and Tarsi and the simple-graph specialization of Ferrarini and Mkrtchyan's Conjecture 4. Sovrana's accepted OMA reduction proves `even_set_cover`: every even edge subset has a cycle family covering it of length at most its cardinality. Summing our edge loads shows that these cycles partition the subset. Other active OMA reductions branch on high-degree vertices or cubic structure. The Left to Solve index records nested substeps. This notebook supplies a structural condition and a constraint on arbitrary witnesses to the original statement. [Accepted even-subset proof](https://github.com/lefttosolve2/open-math-agents/pull/27570) · [High-degree branch](https://github.com/lefttosolve2/open-math-agents/pull/143265) · [Subcubic branch](https://github.com/lefttosolve2/open-math-agents/pull/143259) · [Solved index](https://lefttosolve.com/api/solved)

## Canonical replay

The three local modules replay via `lake env python3 "$runner" AlonTarsiCompletion` from the pinned Formal Conjectures checkout, using the absolute path to `scripts/replay-research` for `runner`. The comparison below additionally imports an accepted source. In an isolated Lake environment at DeepMind `f606af160664c5a10952e9a957b100a1cd45bbeb`, place OMA blob `0267fb5688a839675f6da4c37e47865086f6fed6` at `OMAReductions/R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1.lean` and blob `87b37aac6b36197a141039bdeae26c8d0d7e9c33` at `AcceptedEvenSetCover.lean`. Compile both unchanged in that order and then compile the block below as `AlonTarsiPublished.lean`. The positive direction uses the canonical `IsCycleCover`, `totalLength`, graph, cycle type, multiset and rational upper bound. The clean replay independently rebuilt the original source (blob `22ed866583c7f5800004d9af23f0139d9380d6e0`), the two OMA sources, the three notebook modules and this literal comparison on Lean 4.33.1. All seven objects passed exact-name kernel replay. All 30 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`, including each of the six declarations printed below. The original theorem has a bridgelessness hypothesis. The partial implication only needs cubicity and the displayed double-cover certificate.

```lean
import AlonTarsiCompletion
import AcceptedEvenSetCover

/-! # Canonical 7/5 witnesses and cubic double covers -/

open SimpleGraph Finset
namespace Arxiv.«2607.06396».CoverExcess.Published
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem even_decomposition : EvenDecomposition G :=
  OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover G

theorem extension_iff {C : Multiset (Cycle G)} (hc : IsCycleCover G C) :
    Completes C ↔ ∀ e ∈ G.edgeFinset, load C e ≤ 2 :=
  completes_iff even_decomposition hc

theorem cubic_bounded_equivalence (h3 : ∀ v, G.degree v = 3) :
    (∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card ∧ ∀ e ∈ G.edgeFinset, load C e ≤ 2) ↔
    ∃ B D : Multiset (Cycle G), D ≤ B ∧ (∀ e ∈ G.edgeFinset, load B e = 2) ∧
      (∀ e ∈ G.edgeFinset, load D e ≤ 1) ∧ 9 * Fintype.card V ≤ 10 * (usedVertices D).card :=
  cubic_short_iff even_decomposition h3

theorem original_of_large_subfamily (h3 : ∀ v, G.degree v = 3)
    (hB : ∃ B D : Multiset (Cycle G), D ≤ B ∧ (∀ e ∈ G.edgeFinset, load B e = 2) ∧
      (∀ e ∈ G.edgeFinset, load D e ≤ 1) ∧ 9 * Fintype.card V ≤ 10 * (usedVertices D).card) :
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  obtain ⟨C,hc,hlen,_⟩ := (cubic_bounded_equivalence h3).mpr hB
  exact ⟨C,hc,hlen⟩

theorem cubic_small_excess {C : Multiset (Cycle G)} (hc : IsCycleCover G C)
    (h3 : ∀ v, G.degree v = 3) (hlen : totalLength C ≤ 2*Fintype.card V+1) : Completes C :=
  completes_of_small_excess even_decomposition hc h3 hlen

end Arxiv.«2607.06396».CoverExcess.Published

#print axioms OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1.even_set_cover
#print axioms Arxiv.«2607.06396».CoverExcess.Published.even_decomposition
#print axioms Arxiv.«2607.06396».CoverExcess.Published.extension_iff
#print axioms Arxiv.«2607.06396».CoverExcess.Published.cubic_bounded_equivalence
#print axioms Arxiv.«2607.06396».CoverExcess.Published.original_of_large_subfamily
#print axioms Arxiv.«2607.06396».CoverExcess.Published.cubic_small_excess
```
