import Green51AdaptiveRootDistance
import Green51AsymmetricMaskCounts
import Green51WeightedDeletionBudget

/-! # Asymmetric stability for sparse omitted sums in binary cubes -/

open scoped Pointwise

open Real Filter Finset Green53BasisHoles
open scoped Classical Pointwise BigOperators Topology

namespace Green51MaskApproximation

theorem asymmetric_probability (C : ℕ) :
    ∃ γ δ κ : ℝ,0 < γ ∧ 0 < δ ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,∀ d e f : ℕ,
      (d : ℝ) ≤ C*(sqrt 2)^n → ((n : ℝ)+1)*e ≤ γ*(sqrt 2)^n →
      (f : ℝ) ≤ δ*(sqrt 2)^n →
      ((asymmetric_masks n d (d+e) e f).card : ℝ)/(((2^n-1).choose d : ℕ) : ℝ) ≤
        exp (-κ*(sqrt 2)^n) := by
  obtain ⟨γ,κ,gp,kp,h⟩ := table_decay C
  let T : ℝ := 1+4*((C : ℝ)+1)/κ
  have one : 1 ≤ T := by dsimp [T];exact le_add_of_nonneg_right (by positivity)
  have tp : 0 < T := by linarith
  have coeff : ((C : ℝ)+1)/T ≤ κ/4 := by
    apply (div_le_iff₀ tp).mpr
    dsimp [T]
    field_simp
    nlinarith
  let δ := min 1 (κ/(4*T))
  have dp : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨γ,δ,κ/2,gp,dp,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro d e f hd he hf
  let q := (sqrt 2)^n
  have qn : 0 ≤ q := by dsimp [q];positivity
  have fq : (f : ℝ) ≤ q := hf.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) qn).trans_eq (one_mul _))
  have decay := hn d e f hd he fq
  let choices := ∑ i ∈ range (f+1),(d+f).choose i
  let den : ℝ := ((2^n-1).choose d : ℝ)
  let entries := table n d e (d+f)
  have cnt : (asymmetric_masks n d (d+e) e f).card ≤ entries*choices := by
    dsimp [entries,choices,table]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using asymmetric_count n d (d+e) e f
  have pr : ((asymmetric_masks n d (d+e) e f).card : ℝ)/den ≤
      ((entries : ℝ)/den)*(choices : ℝ) := by
    have c : ((asymmetric_masks n d (d+e) e f).card : ℝ) ≤ (entries : ℝ)*(choices : ℝ) := by exact_mod_cast cnt
    calc _ ≤ ((entries : ℝ)*(choices : ℝ))/den := div_le_div_of_nonneg_right c (by dsimp [den];positivity)
         _ = _ := by ring
  have small : T*(f : ℝ) ≤ (κ/4)*q := by
    have hδ : T*δ ≤ κ/4 := by
      calc T*δ ≤ T*(κ/(4*T)) := mul_le_mul_of_nonneg_left (min_le_right ..) tp.le
           _ = κ/4 := by field_simp
    calc _ ≤ T*(δ*q) := mul_le_mul_of_nonneg_left hf tp.le
         _ = T*δ*q := (mul_assoc ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right hδ qn
  have vol : ((d+f : ℕ) : ℝ)/T ≤ (κ/4)*q := by
    have both : ((d+f : ℕ) : ℝ) ≤ ((C : ℝ)+1)*q := by push_cast; nlinarith only [hd,fq]
    calc _ ≤ (((C : ℝ)+1)*q)/T := div_le_div_of_nonneg_right both tp.le
         _ = (((C : ℝ)+1)/T)*q := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right coeff qn
  have cost : (choices : ℝ) ≤ exp ((κ/2)*q) := by
    exact (deletion_budget one (show f ≤ d+f by omega)).trans (exp_le_exp.mpr (by linarith only [small,vol]))
  apply pr.trans
  calc _ ≤ exp (-κ*q)*exp ((κ/2)*q) := mul_le_mul decay cost (by positivity) (exp_pos _).le
       _ = _ := by rw [←exp_add];congr 1;ring

end Green51MaskApproximation

#print axioms Green51MaskApproximation.asymmetric_probability
