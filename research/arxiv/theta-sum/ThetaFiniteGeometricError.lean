import Mathlib

/-! Uniform finite Euler product limits on phase disks, with explicit truncation error. -/
namespace Arxiv.«2501.03234».ThetaFiniteGeometricError
open Finset Filter
noncomputable section

theorem products {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {C δ : ℝ}
    (hC : 1≤C) (hδ : 0≤δ) (hf : ∀ j∈s,‖f j‖≤C)
    (hg : ∀ j∈s,‖g j‖≤C) (he : ∀ j∈s,‖f j-g j‖≤δ) :
    ‖s.prod f-s.prod g‖ ≤ s.card*C^s.card*δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have subset : s⊆insert j s := subset_insert _ _
    have ih' := ih (fun i hi => hf i (subset hi)) (fun i hi => hg i (subset hi))
      (fun i hi => he i (subset hi))
    have hjm := mem_insert_self j s
    have G : ‖s.prod g‖≤C^s.card := by
      rw [norm_prod]
      exact (prod_le_prod (fun _ _ => norm_nonneg _) (fun i hi => hg i (subset hi))).trans_eq (prod_const _)
    rw [prod_insert hj,prod_insert hj,card_insert_of_notMem hj]
    have eq : f j*s.prod f-g j*s.prod g =
        f j*(s.prod f-s.prod g)+(f j-g j)*s.prod g := by ring
    rw [eq]
    apply (norm_add_le ..).trans
    simp only [norm_mul]
    have A := mul_le_mul (hf j hjm) ih' (norm_nonneg _) (by linarith : 0≤C)
    have D := mul_le_mul (he j hjm) G (norm_nonneg _) hδ
    have H : δ*C^s.card ≤ δ*C^s.card*C := le_mul_of_one_le_right (by positivity) hC
    push_cast
    rw [pow_succ]
    nlinarith only [A,D,H]

def geom (x : ℂ) (B : ℕ) := ∑ i : Fin B,x^i.val

theorem bounds (x : ℂ) (hx : ‖x‖ ≤ 1/2) (B : ℕ) :
    ‖(1-x)⁻¹‖ ≤ 2 ∧ ‖geom x B‖ ≤ 4 ∧ ‖geom x B-(1-x)⁻¹‖ ≤ 2*(1/2:ℝ)^B := by
  have hu : 1/2 ≤ ‖1-x‖ := by
    have := norm_sub_norm_le (1:ℂ) x
    simp only [norm_one] at this
    linarith
  have hn : 1-x≠0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hu)
  have hi : ‖(1-x)⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    linarith
  have ge : geom x B=(1-x^B)*(1-x)⁻¹ := by
    apply (mul_right_cancel₀ hn)
    rw [mul_assoc,inv_mul_cancel₀ hn,mul_one,geom,Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul_neg x B
  have sub : geom x B-(1-x)⁻¹ = -x^B*(1-x)⁻¹ := by rw [ge];ring
  have e : ‖geom x B-(1-x)⁻¹‖ ≤ 2*(1/2:ℝ)^B := by
    rw [sub,norm_mul,norm_neg,norm_pow,mul_comm (2:ℝ)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hi (norm_nonneg _) (by positivity)
  refine ⟨hi,?_,e⟩
  have t := norm_add_le (geom x B-(1-x)⁻¹) ((1-x)⁻¹)
  rw [sub_add_cancel] at t
  have b : (1/2:ℝ)^B≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [t,e,b,hi]

#print axioms products
#print axioms bounds
end
end Arxiv.«2501.03234».ThetaFiniteGeometricError
