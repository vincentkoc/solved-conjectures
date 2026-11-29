import ThetaHardyEndpointNumerators

/-! Denominators above U have L² norm O(U^(-1/16)), uniformly in the numerator windows. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointDenominators
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaRowCorrelations

def decayAt (U : ℕ) := (denominatorWeight U)⁻¹
lemma decay_nonneg (U : ℕ) : 0 ≤ decayAt U := by unfold decayAt denominatorWeight;positivity
lemma decay_zero : Tendsto decayAt atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : 0 < (1/16:ℝ))).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

def whole (T : ℕ) : H := ∑ b ∈ Icc 2 T,(1/(b:ℝ)) • full b

lemma freeze (T : ℕ) : Tendsto (fun J => sections T (fun _ => J) (fun _ => 1)) atTop (𝓝 (whole T)) := by
  apply tendsto_finsetSum
  intro b hb
  exact (tendsto_full (mem_Icc.mp hb).1).const_smul _

lemma trim {U T : ℕ} (hUT : U ≤ T) (K : ℕ → ℕ) :
    sections T K (fun _ => 1)-sections U K (fun _ => 1)=
      sections T K (fun b => if U < b then 1 else 0) := by
  have e : sections U K (fun _ => 1)=sections T K (fun b => if b ≤ U then 1 else 0) := by
    unfold sections
    have hh : Icc 2 U ⊆ Icc 2 T := fun _ hb => mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans hUT⟩
    rw [← sum_subset hh (f:=fun b => ((if b ≤ U then (1:ℝ) else 0)/b) • term b (K b))
      (fun b hb hn => by simp [show ¬b ≤ U from fun h => hn (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,h⟩)])]
    apply sum_congr rfl
    intro b hb
    simp [(mem_Icc.mp hb).2]
  rw [e,sections,sections,sections,← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  by_cases H : b ≤ U <;> simp [H,show U < b ↔ ¬b ≤ U by omega]

theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ U T : ℕ, 0 < U → U ≤ T → ∀ K : ℕ → ℕ,
    ‖sections T K (fun _ => 1)-sections U K (fun _ => 1)‖ ≤ decayAt U*C := by
  obtain ⟨C,hC,HC⟩ := uniform_bound
  refine ⟨C,hC,fun U T hU hUT K => ?_⟩
  rw [trim hUT]
  apply HC _ _ _ _ (decay_nonneg U)
  intro b _
  split_ifs with h
  · rw [abs_one,decayAt,inv_mul_eq_div]
    apply (one_le_div (rpow_pos_of_pos (Nat.cast_pos.mpr hU) _)).mpr
    exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h.le) (by norm_num)
  · simpa using mul_nonneg (decay_nonneg U) (show 0 ≤ denominatorWeight b by unfold denominatorWeight;positivity)

theorem complete_bounds : ∃ C : ℝ, 0 ≤ C ∧ ∀ U T : ℕ, 0 < U → U ≤ T →
    ‖whole T-whole U‖ ≤ decayAt U*C := by
  obtain ⟨C,hC,HC⟩ := bounded
  exact ⟨C,hC,fun U T hU hUT => le_of_tendsto (((freeze T).sub (freeze U)).norm)
    (Eventually.of_forall fun J => HC U T hU hUT (fun _ => J))⟩

lemma limit_exists : ∃ F : H, Tendsto whole atTop (𝓝 F) := by
  apply cauchySeq_tendsto_of_complete
  obtain ⟨C,hC,HC⟩ := complete_bounds
  rw [Metric.cauchySeq_iff']
  intro ε he
  have Z : Tendsto (fun U => decayAt U*C) atTop (𝓝 0) := by simpa using decay_zero.mul_const C
  obtain ⟨U,hU,h⟩ := ((eventually_ge_atTop 1).and (Z.eventually_lt_const he)).exists
  exact ⟨U,fun T hT => by rw [dist_eq_norm];exact (HC U T hU hT).trans_lt h⟩

def endpoint : H := limit_exists.choose
theorem endpoint_limit : Tendsto whole atTop (𝓝 endpoint) := limit_exists.choose_spec

theorem tail : ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℕ, 0 < U → ‖endpoint-whole U‖ ≤ decayAt U*C := by
  obtain ⟨C,hC,HC⟩ := complete_bounds
  exact ⟨C,hC,fun U hU => le_of_tendsto ((endpoint_limit.sub_const _).norm)
    ((eventually_ge_atTop U).mono fun T hT => HC U T hU hT)⟩

#print axioms bounded
#print axioms endpoint_limit
#print axioms tail
end Arxiv.«2501.03234».ThetaHardyEndpointDenominators
