import AlonTarsiCubicExcess

/-! # Extension of a given cover to a cycle double cover -/

open Finset SimpleGraph
namespace Arxiv.«2607.06396».CoverExcess
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The finite even-edge-set decomposition available for the original cycle type. -/
def EvenDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset (Sym2 V), S ⊆ G.edgeFinset → (∀ v, Even (S.filter (v ∈ ·)).card) →
    ∃ D : Multiset (Cycle G), (∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges) ∧ totalLength D ≤ S.card

/-- The original family remains a submultiset after completion. -/
def Completes (C : Multiset (Cycle G)) : Prop :=
  ∃ D : Multiset (Cycle G), ∀ e ∈ G.edgeFinset, load (C+D) e = 2

theorem partition_loads {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {D : Multiset (Cycle G)} (hc : ∀ e ∈ S, ∃ c ∈ D, e ∈ c.edges)
    (hL : totalLength D ≤ S.card) : ∀ e ∈ G.edgeFinset,
      load D e = if e ∈ S then 1 else 0 := by
  have hlo (e) (_he : e ∈ G.edgeFinset) : (if e ∈ S then 1 else 0) ≤ load D e := by
    split_ifs with h <;> first | exact (covered_edge_iff D e).mp (hc e h) | omega
  have hs : G.edgeFinset.filter (· ∈ S) = S := by ext e; simp [hS]
  have heq : (∑ e ∈ G.edgeFinset, if e ∈ S then 1 else 0) = ∑ e ∈ G.edgeFinset, load D e := by
    apply le_antisymm (Finset.sum_le_sum hlo)
    simpa only [Finset.sum_boole,hs,Nat.cast_id,sum_load] using hL
  exact fun e he => ((Finset.sum_eq_sum_iff_of_le hlo).mp heq e he).symm

theorem completes_iff (hdec : EvenDecomposition G) {C : Multiset (Cycle G)}
    (hC : IsCycleCover G C) : Completes C ↔ ∀ e ∈ G.edgeFinset, load C e ≤ 2 := by
  constructor
  · rintro ⟨D,hD⟩ e he
    have h := hD e he
    rw [load_add] at h
    omega
  · intro hmax
    let S := G.edgeFinset.filter (fun e => load C e = 1)
    have hS : S ⊆ G.edgeFinset := Finset.filter_subset _ _
    have hload (e) (he : e ∈ G.edgeFinset) :
        load C e + (if e ∈ S then 1 else 0) = 2 := by
      have h1 := (cover_iff_load_pos C).mp hC e he
      have h2 := hmax e he
      simp only [S,Finset.mem_filter,he,true_and]
      split_ifs <;> omega
    have heven (v : V) : Even (S.filter (v ∈ ·)).card := by
      have hs : (G.incidenceFinset v).filter (· ∈ S) = S.filter (v ∈ ·) := by
        ext e
        rw [incidenceFinset_eq_filter]
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hS h.1,h.2⟩,h.1⟩⟩
      have h := Finset.sum_congr (s₁ := G.incidenceFinset v) rfl
        (fun e he => hload e (G.incidenceFinset_subset v he))
      rw [Finset.sum_add_distrib, Finset.sum_boole, hs, Finset.sum_const,smul_eq_mul] at h
      change (∑ e ∈ G.incidenceFinset v, load C e) + (S.filter (v ∈ ·)).card =
          (G.incidenceFinset v).card * 2 at h
      obtain ⟨k,hk⟩ := even_incident_load C v
      exact ⟨(G.incidenceFinset v).card-k,by omega⟩
    obtain ⟨D,hcov,hlen⟩ := hdec S hS heven
    exact ⟨D,fun e he => by rw [load_add,partition_loads hS hcov hlen e he,hload e he]⟩

theorem completes_of_small_excess (hdec : EvenDecomposition G) {C : Multiset (Cycle G)}
    (hC : IsCycleCover G C) (hcubic : ∀ v, G.degree v = 3)
    (hL : totalLength C ≤ 2 * Fintype.card V + 1) : Completes C :=
  (completes_iff hdec hC).mpr fun _ he => small_excess_load_le_two hC hcubic hL he

/-- In a double cover, the total length is twice the number of edges. -/
theorem double_length {B : Multiset (Cycle G)} (hB : ∀ e ∈ G.edgeFinset, load B e = 2) :
    totalLength B = 2 * G.edgeFinset.card := by
  rw [← sum_load,Finset.sum_congr rfl hB,Finset.sum_const,smul_eq_mul,mul_comm]

/-- An edge-disjoint removable subfamily of a double cover gives a cover of the complement. -/
theorem remove_disjoint {B D : Multiset (Cycle G)} (hD : D ≤ B)
    (hB : ∀ e ∈ G.edgeFinset, load B e = 2) (hone : ∀ e ∈ G.edgeFinset, load D e ≤ 1) :
    ∃ C : Multiset (Cycle G), B = C+D ∧ IsCycleCover G C ∧ (∀ e ∈ G.edgeFinset, load C e ≤ 2) ∧
      totalLength C + totalLength D = 2 * G.edgeFinset.card := by
  classical
  have heq := tsub_add_cancel_of_le hD
  have h (e) (he : e ∈ G.edgeFinset) : load (B-D) e + load D e = 2 := by
    rw [← load_add, heq, hB e he]
  refine ⟨B-D,heq.symm,(cover_iff_load_pos _).mpr (fun e he => ?_),fun e he => ?_,?_⟩
  · have := hone e he
    have := h e he
    omega
  · have := h e he
    omega
  · rw [← totalLength_add,heq,double_length hB]

/-- Exact characterization of the original 7/5 bound among covers of maximum edge load two. -/
theorem bounded_short_iff (hdec : EvenDecomposition G) :
    (∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card ∧ ∀ e ∈ G.edgeFinset, load C e ≤ 2) ↔
    ∃ B D : Multiset (Cycle G), D ≤ B ∧ (∀ e ∈ G.edgeFinset, load B e = 2) ∧
      (∀ e ∈ G.edgeFinset, load D e ≤ 1) ∧ 3 * G.edgeFinset.card ≤ 5 * totalLength D := by
  constructor
  · rintro ⟨C,hC,hL,hmax⟩
    obtain ⟨D,hD⟩ := (completes_iff hdec hC).mpr hmax
    have hd := double_length hD
    rw [totalLength_add] at hd
    have hlen := (totalLength_le_seven_fifths_iff G C).mp hL
    refine ⟨C+D,D,le_add_self,hD,fun e he => ?_,by omega⟩
    have hh := hD e he
    rw [load_add] at hh
    have := (cover_iff_load_pos C).mp hC e he
    omega
  · rintro ⟨B,D,hDB,hB,hD,hL⟩
    obtain ⟨C,_,hc,hm,hlen⟩ := remove_disjoint hDB hB hD
    exact ⟨C,hc,(totalLength_le_seven_fifths_iff G _).mpr (by omega),hm⟩

/-- Vertices used by the indicated subfamily, measured by incident edge loads. -/
def usedVertices (D : Multiset (Cycle G)) : Finset V :=
  Finset.univ.filter fun v => 0 < ∑ e ∈ G.incidenceFinset v, load D e

/-- An edge-disjoint cycle family in a cubic graph is also vertex-disjoint. -/
theorem used_card_eq_length (D : Multiset (Cycle G)) (hcubic : ∀ v, G.degree v = 3)
    (hone : ∀ e ∈ G.edgeFinset, load D e ≤ 1) : (usedVertices D).card = totalLength D := by
  have hlocal (v : V) : (∑ e ∈ G.incidenceFinset v, load D e) =
      2 * (if 0 < ∑ e ∈ G.incidenceFinset v, load D e then 1 else 0) := by
    have hh := Finset.sum_le_sum (s := G.incidenceFinset v) (fun e he =>
      hone e (G.incidenceFinset_subset v he))
    simp only [Finset.sum_const,smul_eq_mul,mul_one,card_incidenceFinset_eq_degree,hcubic] at hh
    obtain ⟨k,hk⟩ := even_incident_load D v
    split_ifs <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hlocal v)
  rw [total_incidence,← Finset.mul_sum,Finset.sum_boole] at h
  change 2 * totalLength D = 2 * (usedVertices D).card at h
  omega

theorem cubic_short_iff (hdec : EvenDecomposition G) (hcubic : ∀ v, G.degree v = 3) :
    (∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card ∧ ∀ e ∈ G.edgeFinset, load C e ≤ 2) ↔
    ∃ B D : Multiset (Cycle G), D ≤ B ∧ (∀ e ∈ G.edgeFinset, load B e = 2) ∧
      (∀ e ∈ G.edgeFinset, load D e ≤ 1) ∧ 9 * Fintype.card V ≤ 10 * (usedVertices D).card := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  simp_rw [hcubic] at hdeg
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hdeg
  rw [bounded_short_iff hdec]
  constructor <;> rintro ⟨B,D,hle,hB,hD,hlen⟩ <;> refine ⟨B,D,hle,hB,hD,?_⟩
  · rw [used_card_eq_length D hcubic hD]
    omega
  · rw [used_card_eq_length D hcubic hD] at hlen
    omega

/-- All possible cubic witnesses to the upstream inequality obey this threshold bound. -/
theorem short_heavy_endpoints {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3)
    (hL : (totalLength C : ℚ) ≤ 7 / 5 * G.edgeFinset.card) (t : ℕ) :
    10 * (t * (Finset.univ.filter fun v => ∃ e ∈ G.incidenceFinset v,
      2+t ≤ load C e).card) ≤ Fintype.card V := by
  have h := heavy_endpoints_budget hC hcubic t
  have hlen := (totalLength_le_seven_fifths_iff G C).mp hL
  have hd := G.sum_degrees_eq_twice_card_edges
  simp_rw [hcubic] at hd
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hd
  omega

end Arxiv.«2607.06396».CoverExcess

#print axioms Arxiv.«2607.06396».CoverExcess.partition_loads
#print axioms Arxiv.«2607.06396».CoverExcess.completes_iff
#print axioms Arxiv.«2607.06396».CoverExcess.completes_of_small_excess
#print axioms Arxiv.«2607.06396».CoverExcess.double_length
#print axioms Arxiv.«2607.06396».CoverExcess.remove_disjoint
#print axioms Arxiv.«2607.06396».CoverExcess.bounded_short_iff
#print axioms Arxiv.«2607.06396».CoverExcess.used_card_eq_length
#print axioms Arxiv.«2607.06396».CoverExcess.cubic_short_iff
#print axioms Arxiv.«2607.06396».CoverExcess.short_heavy_endpoints
