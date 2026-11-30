import FormalConjectures.Arxiv.«2607.06396».AlonTarsi

/-! # Edge multiplicities in a short cycle cover -/

open Finset SimpleGraph
namespace Arxiv.«2607.06396».CoverExcess

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of members of the multiset whose edge list contains this edge. -/
def load (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.map (fun c => if e ∈ c.edges then 1 else 0)).sum

omit [Fintype V] [DecidableRel G.Adj] in
theorem load_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    load (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + load C e := by
  simp [load]

omit [Fintype V] [DecidableRel G.Adj] in
theorem covered_edge_iff (C : Multiset (Cycle G)) (e : Sym2 V) :
    (∃ c ∈ C, e ∈ c.edges) ↔ 0 < load C e := by
  induction C using Multiset.induction_on with
  | empty => simp [load]
  | cons c D ih =>
    rw [load_cons]
    by_cases h : e ∈ c.edges <;> simp [h, ih, Multiset.mem_cons, or_and_right, exists_or]

theorem cover_iff_load_pos (C : Multiset (Cycle G)) :
    IsCycleCover G C ↔ ∀ e ∈ G.edgeFinset, 0 < load C e :=
  forall_congr' fun e => forall_congr' fun _ => covered_edge_iff C e

omit [Fintype V] [DecidableRel G.Adj] in
theorem load_add (C D : Multiset (Cycle G)) (e : Sym2 V) : load (C+D) e = load C e+load D e := by
  simp [load]

theorem sum_load (C : Multiset (Cycle G)) :
    ∑ e ∈ G.edgeFinset, load C e = totalLength C := by
  induction C using Multiset.induction_on with
  | empty => simp [load]
  | cons c C ih =>
    have hset : G.edgeFinset.filter (· ∈ c.edges) = c.edges.toFinset := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
      exact fun h => mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet h)
    have hcycle : (∑ e ∈ G.edgeFinset, if e ∈ c.edges then 1 else 0) = c.length := by
      rw [Finset.sum_boole, hset]
      change c.walk.edges.toFinset.card = c.walk.length
      rw [List.toFinset_card_of_nodup c.isCycle.isTrail.edges_nodup]
      exact c.walk.length_edges
    simp only [load_cons, Finset.sum_add_distrib, hcycle, ih, totalLength, Multiset.map_cons,
      Multiset.sum_cons]

/-- Every vertex has even total incident load, including repeated cycles. -/
theorem even_incident_load (C : Multiset (Cycle G)) (v : V) :
    Even (∑ e ∈ G.incidenceFinset v, load C e) := by
  induction C using Multiset.induction_on with
  | empty => simp [load]
  | cons c C ih =>
    simp only [load_cons, Finset.sum_add_distrib]
    apply Even.add _ ih
    have hset : (G.incidenceFinset v).filter (· ∈ c.edges) = c.edges.toFinset.filter (v ∈ ·) := by
      ext e
      simp only [mem_filter, List.mem_toFinset, mem_incidenceFinset]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨c.walk.edges_subset_edgeSet h.1,h.2⟩,h.1⟩⟩
    rw [Finset.sum_boole, hset]
    have ht := c.isCycle.isTrail
    have he := (ht.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (ht.edges_nodup.filter _),
      List.toFinset_filter] at he
    simpa [Cycle.edges] using he

end Arxiv.«2607.06396».CoverExcess

#print axioms Arxiv.«2607.06396».CoverExcess.load_cons
#print axioms Arxiv.«2607.06396».CoverExcess.covered_edge_iff
#print axioms Arxiv.«2607.06396».CoverExcess.cover_iff_load_pos
#print axioms Arxiv.«2607.06396».CoverExcess.load_add
#print axioms Arxiv.«2607.06396».CoverExcess.sum_load
#print axioms Arxiv.«2607.06396».CoverExcess.even_incident_load
