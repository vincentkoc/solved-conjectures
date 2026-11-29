import Mathlib

/-! # Rounding a density-dependent proportion of Hamming sections -/

open scoped Pointwise

open Finset Real
open scoped Classical
namespace Green51DensityResponse

theorem round_allocation {m Q : ℕ} (mp : 0 < m) (fit : m ≤ Q) {δ : ℝ} (enough : (m:ℝ) ≤ δ*Q) :
    ∃ K l : ℕ, Q=m*K+l ∧ (l:ℝ) ≤ δ*Q ∧ (m:ℝ)*K ≤ max 0 (1-δ)*Q+m := by
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  have qp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let x : ℝ := max 0 (1-δ)*Q/m
  let K := ⌈x⌉₊
  have xpos : 0 ≤ x := by unfold x; positivity
  have lo : x ≤ (K:ℝ) := Nat.le_ceil _
  have hi : (K:ℝ) < x+1 := Nat.ceil_lt_add_one xpos
  have id : x*m=max 0 (1-δ)*Q := div_mul_cancel₀ _ mp'.ne'
  have upper : (m:ℝ)*K ≤ max 0 (1-δ)*Q+m := by nlinarith only [mul_lt_mul_of_pos_right hi mp',id]
  have inside : max 0 (1-δ)*(Q:ℝ)+m ≤ Q := by
    rcases le_total (1-δ) 0 with h|h
    · rw [max_eq_left h,zero_mul,zero_add];exact_mod_cast fit
    · rw [max_eq_right h];linarith only [enough]
  have cap : m*K ≤ Q := by exact_mod_cast upper.trans inside
  obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le cap
  refine ⟨K,l,eq,?_,upper⟩
  have eq' : (Q:ℝ)=(m:ℝ)*K+l := by exact_mod_cast eq
  have lower := mul_le_mul_of_nonneg_right (le_max_right 0 (1-δ)) qp.le
  nlinarith only [lower,id,mul_le_mul_of_nonneg_right lo mp'.le,eq']

end Green51DensityResponse

#print axioms Green51DensityResponse.round_allocation
