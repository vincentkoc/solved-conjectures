import CunninghamJonesArchimedeanRoots
import CunninghamJonesEvaluationHeights
import CunninghamJonesOrdinaryUnitEquation

/-! Uniform field-relative heights from integrality and the archimedean bound on every conjugate. -/
namespace CunninghamChain.JonesUnitEquations
open Finset NumberField Height Real
open scoped NumberField

theorem height_integral {K : Type} [Field K] [NumberField K] {x : K}
    (int : IsIntegral ℤ x) (arch : ∀ σ : K →+* ℂ,‖σ x‖≤4) :
    logHeight₁ x≤(totalWeight K:ℝ)*log 4 := by
  let a : 𝓞 K := ⟨x,int⟩
  have f (v : FinitePlace K) : log⁺ (v x)=0 := by
    apply (posLog_eq_zero_iff _).mpr
    have v0 : 0≤v x := FinitePlace.norm_embedding_eq v x ▸ norm_nonneg _
    rw [abs_of_nonneg v0]
    exact FinitePlace.norm_embedding_eq v x ▸ FinitePlace.norm_le_one K v.maximalIdeal a
  rw [NumberField.logHeight₁_eq]
  simp only [f,finsum_zero,add_zero]
  calc
    _ ≤ ∑ v : InfinitePlace K,(v.mult:ℝ)*log 4 := by
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have b : v x≤4 := v.norm_embedding_eq x ▸ arch v.embedding
      have v0 : 0≤v x := v.norm_embedding_eq x ▸ norm_nonneg _
      rw [posLog_eq_log_max_one v0]
      exact log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left ..)) (max_le (by norm_num) b)
    _ = _ := by rw [←sum_mul,NumberField.totalWeight_eq_sum_mult];norm_cast

theorem node_height_uniform {j : ℕ} (hj : 0<j) (i : Node j) :
    logHeight₁ (point i)≤3*(j.factorial:ℝ) := by
  have hg:=height_integral (show IsIntegral ℤ (i:Tower j) from ⟨fibre j,(fibre_shape j).2,node_eq_int i⟩)
    (integral_node_disk hj i)
  have h2:=height_int_le (K:=Tower j) 2 (k:=1) (by decide)
  norm_num at h2
  have m:=logHeight₁_mul_le (2:Tower j) ((i:Tower j)⁻¹)
  rw [←div_eq_mul_inv,logHeight₁_inv] at m
  have l2:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l4 : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  rw [l4] at hg
  have w : (totalWeight (Tower j):ℝ)≤(j.factorial:ℝ) := by
    exact_mod_cast (NumberField.totalWeight_eq_finrank (Tower j)).le.trans (tower_degree_le hj)
  change logHeight₁ (2/(i:Tower j))≤_
  nlinarith only [hg,h2,m,w,mul_nonneg (show (0:ℝ)≤totalWeight (Tower j) by positivity)
    (show 0≤1-log 2 by linarith)]

#print axioms node_height_uniform
end CunninghamChain.JonesUnitEquations
