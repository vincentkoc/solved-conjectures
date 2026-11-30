import AlonTarsiCoverLoad

/-! # Cubic lower bound and the support of unusually high edge multiplicities -/

open Finset SimpleGraph
namespace Arxiv.«2607.06396».CoverExcess

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Count each edge load at its two distinct endpoints. -/
theorem total_incidence (C : Multiset (Cycle G)) :
    ∑ v, ∑ e ∈ G.incidenceFinset v, load C e = 2 * totalLength C := by
  simp_rw [incidenceFinset_eq_filter,Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ G.edgeFinset, 2 * load C e := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter]
      have heq : Finset.univ.filter (fun v : V => v ∈ e) = e.toFinset := by
        ext v
        simp
      rw [heq,Finset.sum_const,Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)]
      simp [two_mul]
    _ = _ := by rw [← Finset.mul_sum,sum_load]

theorem four_le_incident {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    {v : V} (hv : G.degree v = 3) : 4 ≤ ∑ e ∈ G.incidenceFinset v, load C e := by
  have hlo : (∑ _e ∈ G.incidenceFinset v, 1) ≤ ∑ e ∈ G.incidenceFinset v, load C e :=
    Finset.sum_le_sum (fun e he => (cover_iff_load_pos C).mp hC e (G.incidenceFinset_subset v he))
  simp only [Finset.sum_const,smul_eq_mul,mul_one,card_incidenceFinset_eq_degree,hv] at hlo
  obtain ⟨k,hk⟩ := even_incident_load C v
  omega

theorem cubic_lower_bound {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3) : 2 * Fintype.card V ≤ totalLength C := by
  have h : (∑ _v : V, 4) ≤ ∑ v, ∑ e ∈ G.incidenceFinset v, load C e :=
    Finset.sum_le_sum (fun v _ => four_le_incident hC (hcubic v))
  rw [total_incidence] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

/-- A heavy edge forces both endpoints to exceed the minimum incident load. -/
theorem six_le_incident_of_heavy {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    {v : V} (hv : G.degree v = 3) {e : Sym2 V} (he : e ∈ G.incidenceFinset v)
    (hh : 3 ≤ load C e) : 6 ≤ ∑ f ∈ G.incidenceFinset v, load C f := by
  have hrest : (∑ _f ∈ (G.incidenceFinset v).erase e, 1) ≤
      ∑ f ∈ (G.incidenceFinset v).erase e, load C f :=
    Finset.sum_le_sum fun f hf => (cover_iff_load_pos C).mp hC f
      (G.incidenceFinset_subset v (Finset.mem_of_mem_erase hf))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem he,
    card_incidenceFinset_eq_degree, hv] at hrest
  obtain ⟨k,hk⟩ := even_incident_load C v
  have hsplit := Finset.add_sum_erase (G.incidenceFinset v) (load C) he
  omega

/-- Every vertex of excess load uses a unit of the global length excess. -/
theorem defect_budget {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3) :
    2 * Fintype.card V + (Finset.univ.filter fun v => 6 ≤ ∑ e ∈ G.incidenceFinset v, load C e).card
      ≤ totalLength C := by
  have hlocal (v : V) :
      4 + 2*(if 6 ≤ ∑ e ∈ G.incidenceFinset v, load C e then 1 else 0) ≤
        ∑ e ∈ G.incidenceFinset v, load C e := by
    split_ifs with h
    · simpa using h
    · simpa using four_le_incident hC (hcubic v)
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hlocal v
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,total_incidence] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id] at h
  omega

theorem small_excess_load_le_two {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3) (hL : totalLength C ≤ 2 * Fintype.card V + 1)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) : load C e ≤ 2 := by
  by_contra! hh
  have hsub : e.toFinset ⊆ (Finset.univ.filter fun v => 6 ≤ ∑ f ∈ G.incidenceFinset v, load C f) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,six_le_incident_of_heavy hC (hcubic v) ?_ hh⟩
    exact (G.mem_incidenceFinset v e).mpr ⟨mem_edgeFinset.mp he,Sym2.mem_toFinset.mp hv⟩
  have hn := Finset.card_le_card hsub
  rw [Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)] at hn
  have hb := defect_budget hC hcubic
  omega

/-- In each cycle using an edge, another incidence occurs at each endpoint. -/
theorem twice_load_le_incident (C : Multiset (Cycle G)) {v : V} {e : Sym2 V}
    (he : e ∈ G.incidenceFinset v) :
    2 * load C e ≤ ∑ f ∈ G.incidenceFinset v, load C f := by
  induction C using Multiset.induction_on with
  | empty => simp [load]
  | cons c C ih =>
    simp only [load_cons,Finset.sum_add_distrib,Nat.mul_add]
    apply Nat.add_le_add _ ih
    split_ifs with h
    · have hpos := Finset.single_le_sum (f := fun f => if f ∈ c.edges then 1 else 0)
          (fun _ _ => Nat.zero_le _) he
      simp only [if_pos h] at hpos
      obtain ⟨k,hk⟩ := even_incident_load (c ::ₘ (0 : Multiset (Cycle G))) v
      have hs (f : Sym2 V) : load (c ::ₘ (0 : Multiset (Cycle G))) f =
          (if f ∈ c.edges then 1 else 0) := by rw [load_cons]; simp [load]
      simp_rw [hs] at hk
      omega
    · simp

/-- All endpoints touched by a load of at least t+2 share the same length budget. -/
theorem heavy_endpoints_budget {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3) (t : ℕ) :
    2 * Fintype.card V + t * (Finset.univ.filter fun v =>
      ∃ e ∈ G.incidenceFinset v, 2+t ≤ load C e).card ≤ totalLength C := by
  classical
  let P (v : V) := ∃ e ∈ G.incidenceFinset v, 2+t ≤ load C e
  have hlocal (v : V) : 4 + (2*t)*(if P v then 1 else 0) ≤ ∑ e ∈ G.incidenceFinset v, load C e := by
    split_ifs with h
    · obtain ⟨e,he,ht⟩ := h
      have hd := twice_load_le_incident C he
      simp only [mul_one]
      omega
    · simpa using four_le_incident hC (hcubic v)
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hlocal v
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,total_incidence] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.cast_id] at h
  change 2 * Fintype.card V + t * (Finset.univ.filter P).card ≤ totalLength C
  rw [Nat.mul_assoc] at h
  change Fintype.card V * 4 + 2 * (t * (Finset.univ.filter P).card) ≤ 2 * totalLength C at h
  omega

/-- Independent thresholds can be charged at different vertices in the same cover. -/
theorem vertex_budget {C : Multiset (Cycle G)} (hC : IsCycleCover G C)
    (hcubic : ∀ v, G.degree v = 3) (w : V → ℕ)
    (hw : ∀ v, 0 < w v → ∃ e ∈ G.incidenceFinset v, 2 + w v ≤ load C e) :
    2 * Fintype.card V + ∑ v, w v ≤ totalLength C := by
  have hlocal (v : V) : 4 + 2 * w v ≤ ∑ f ∈ G.incidenceFinset v, load C f := by
    by_cases hz : w v = 0
    · simpa [hz] using four_le_incident hC (hcubic v)
    · obtain ⟨e,he,hle⟩ := hw _ (Nat.pos_of_ne_zero hz)
      have h := twice_load_le_incident C he
      omega
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hlocal v
  rw [Finset.sum_add_distrib,← Finset.mul_sum,total_incidence] at h
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  omega

end Arxiv.«2607.06396».CoverExcess

#print axioms Arxiv.«2607.06396».CoverExcess.total_incidence
#print axioms Arxiv.«2607.06396».CoverExcess.four_le_incident
#print axioms Arxiv.«2607.06396».CoverExcess.cubic_lower_bound
#print axioms Arxiv.«2607.06396».CoverExcess.six_le_incident_of_heavy
#print axioms Arxiv.«2607.06396».CoverExcess.defect_budget
#print axioms Arxiv.«2607.06396».CoverExcess.small_excess_load_le_two
#print axioms Arxiv.«2607.06396».CoverExcess.twice_load_le_incident
#print axioms Arxiv.«2607.06396».CoverExcess.heavy_endpoints_budget
#print axioms Arxiv.«2607.06396».CoverExcess.vertex_budget
