import ThetaConductorDecay

/-! An absolutely summable envelope for the Euler correction, uniform in the conductor and character. -/
namespace Arxiv.«2501.03234».ThetaUniformEulerCutoff
open Finset Real Filter Complex DirichletCharacter ThetaDirichletEuler
noncomputable section

def envelope (n : ℕ) : ℝ := 4^16*(n:ℝ)^(-(3/2):ℝ)

theorem summable : Summable envelope :=
  (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2):ℝ) < -1)).mul_left _

theorem bound {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖weight χ n‖ ≤ envelope n := by
  classical
  by_cases hn : n=0
  · simp [hn,weight,envelope]
  have hpos := Nat.cast_pos (α:=ℝ).mpr (Nat.pos_of_ne_zero hn)
  let c := fun l : ℕ => if l<16 then (4:ℝ) else 1
  have fac (l : ℕ) (hl : l∈n.primeFactors) : ‖factor χ l‖ ≤ c l*(l:ℝ)^(1/2:ℝ) := by
    obtain ⟨pr,_,_⟩ := Nat.mem_primeFactors.mp hl
    have h := factor_bound χ pr
    have one : (1:ℝ) ≤ (l:ℝ)^(1/2:ℝ) := Real.one_le_rpow (by exact_mod_cast pr.one_le) (by norm_num)
    by_cases h2 : l=2
    · simp [h2,factor,c,Real.rpow_nonneg]
    have h3 : (3:ℝ) ≤ l := by exact_mod_cast (show 3≤l by have := pr.two_le;omega)
    have h4 : ‖factor χ l‖ ≤ 4 := h.trans (by
      apply (div_le_iff₀ (by linarith : 0<(l:ℝ)-1)).mpr;linarith)
    by_cases hl' : l<16
    · simp only [c,if_pos hl'];linarith
    · simp only [c,if_neg hl',one_mul]
      apply h4.trans
      rw [←Real.sqrt_eq_rpow];apply Real.le_sqrt_of_sq_le
      exact_mod_cast (show 4^2≤l by omega)
  have H : (∏ l∈n.primeFactors,c l) ≤ 4^16 := by
    simp only [c,←prod_filter]
    rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4)
    exact (card_le_card (show (n.primeFactors.filter (fun l => l<16))⊆range 16 from
      fun l hl => mem_range.mpr (mem_filter.mp hl).2)).trans_eq (card_range _)
  have pp : (∏ l∈n.primeFactors,(l:ℝ)^(1/2:ℝ)) ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [Real.finsetProd_rpow _ _ (fun l _ => Nat.cast_nonneg l)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  rw [weight,norm_div,norm_prod,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (∏ l∈n.primeFactors,(c l*(l:ℝ)^(1/2:ℝ)))/(n:ℝ)^2 := by
           exact div_le_div_of_nonneg_right (prod_le_prod (fun _ _ => norm_nonneg _) fac) (sq_nonneg _)
    _ ≤ (4^16*(n:ℝ)^(1/2:ℝ))/(n:ℝ)^2 := by
           rw [prod_mul_distrib]
           apply div_le_div_of_nonneg_right _ (sq_nonneg _)
           exact mul_le_mul H pp (prod_nonneg (fun l _ => Real.rpow_nonneg (Nat.cast_nonneg l) _)) (by norm_num)
    _ = _ := by
           rw [mul_div_assoc,←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_sub hpos]
           norm_num [envelope]

set_option maxHeartbeats 850000 in
theorem uniform {ε : ℝ} (hε : 0<ε) : ∀ᶠ T : ℕ in atTop,∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ‖(∑' n,weight χ n)-∑ n∈range T,weight χ n‖ < ε := by
  filter_upwards [(tendsto_sum_nat_add envelope).eventually_lt_const hε] with T hT
  intro q χ
  have H := summable_weight χ
  have H₁ := (H.of_norm : Summable (weight χ)).sum_add_tsum_nat_add T
  rw [←H₁,add_sub_cancel_left]
  apply lt_of_le_of_lt _ hT
  apply (norm_tsum_le_tsum_norm (f:=fun n : ℕ => weight χ (n+T)) ((summable_nat_add_iff T).mpr H)).trans
  exact ((summable_nat_add_iff T).mpr H).tsum_le_tsum (fun n => bound χ _) ((summable_nat_add_iff T).mpr summable)

#print axioms bound
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaUniformEulerCutoff
