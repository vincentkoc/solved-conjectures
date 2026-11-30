import Green51EmptyGraphBound

/-! # Deviations of the graph count below half its expectation -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

theorem half_fraction {W : Type*} [Fintype W] [Nonempty W] (w : W → ℕ) {μ e : ℝ} (pos : 0<μ)
    (first : ∑ a : W,(w a:ℝ)=Fintype.card W*μ)
    (second : ∑ a : W,(w a:ℝ)^2≤ Fintype.card W*μ^2*(1+e)) :
    ((univ.filter (fun a : W => (w a:ℝ)≤μ/2)).card:ℝ)/Fintype.card W≤4*e := by
  classical
  have bound : ∑ a : W,(if (w a:ℝ)≤μ/2 then μ^2 else 0)≤∑ a : W,4*((w a:ℝ)-μ)^2 := by
    apply sum_le_sum
    intro a _
    by_cases h : (w a:ℝ)≤μ/2
    · rw [if_pos h]
      nlinarith [mul_nonneg (show 0≤μ-2*(w a:ℝ) by linarith) (show 0≤3*μ-2*(w a:ℝ) by linarith)]
    · simp [h,sq_nonneg]
  rw [←sum_filter,←mul_sum] at bound
  simp only [sum_const,nsmul_eq_mul] at bound
  have expand : ∑ a : W,((w a:ℝ)-μ)^2 =
      (∑ a : W,(w a:ℝ)^2)-2*μ*(∑ a : W,(w a:ℝ))+(Fintype.card W)*μ^2 := by
    simp_rw [show ∀ a : W,((w a:ℝ)-μ)^2=(w a:ℝ)^2-(2*μ)*(w a:ℝ)+μ^2 by intro a;ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
    simp
  rw [expand,first] at bound
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=W))).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
  nlinarith only [bound,second]

theorem graph_lower_half (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    ((univ.filter (fun a : Trial n r k => ((witnesses graph a).card:ℝ)≤ graphMean n r k/2)).card:ℝ)/
      (Fintype.card (Trial n r k))≤4*((r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ))) := by
  apply half_fraction (fun a : Trial n r k => (witnesses graph a).card) (expected_pos n k hr)
  · rw [sample_count,first_moment]
  · rw [sample_count,second_moment n k hr]
    have bound := rank_excess n k large
    have pos : 0≤ pop n r k*((clear r)^k)^2*family n r := by unfold pop family;positivity
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left bound pos
      _ = _ := by unfold family graphMean;ring

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.half_fraction
#print axioms Green51FlatMultiplicityLaw.graph_lower_half
