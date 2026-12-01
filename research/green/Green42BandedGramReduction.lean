import Mathlib

/-! Eliminate one pivot in an interval-banded family of Gram vectors.
A zero pivot contributes a zero column. -/

open scoped InnerProductSpace

namespace Green42BandedGramReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def unit (q : E) : E := ‖q‖⁻¹ • q

noncomputable def component (q x : E) : ℝ := ⟪x,unit q⟫_ℝ

noncomputable def residual (q x : E) : E := x-component q x • unit q

theorem unit_inner {q : E} (hq : q ≠ 0) : ⟪unit q,unit q⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq]
  simp [unit,norm_smul,hq]

theorem split (q x y : E) :
    ⟪x,y⟫_ℝ = component q x*component q y + ⟪residual q x,residual q y⟫_ℝ := by
  by_cases h : q=0
  · subst q
    simp [unit,residual,component]
  · simp only [residual,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      unit_inner h, mul_one]
    rw [show ⟪unit q,y⟫_ℝ = ⟪y,unit q⟫_ℝ from real_inner_comm ..]
    unfold component
    ring

theorem drop_pivot (q : E) : residual q q = 0 := by
  by_cases h : q=0
  · subst q
    simp [residual,component,unit]
  · have hq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp only [residual,component,unit,real_inner_smul_right,real_inner_self_eq_norm_sq,
      smul_smul]
    rw [show ‖q‖⁻¹ * ‖q‖^2 * ‖q‖⁻¹ = 1 by field_simp,one_smul,sub_self]

theorem component_zero {q x : E} (h : ⟪q,x⟫_ℝ=0) : component q x=0 := by
  rw [component,unit,real_inner_smul_right,show ⟪x,q⟫_ℝ = ⟪q,x⟫_ℝ from real_inner_comm ..,h,mul_zero]

theorem residual_zero (q : E) : residual q 0=0 := by simp [residual,component]

theorem pivot_column {v : ℕ → E} {t N : ℕ} (old : ∀ i<t, v i=0)
    (band : ∀ i j, i+N≤j → ⟪v i,v j⟫_ℝ=0) {i : ℕ} (off : i<t ∨ t+N ≤ i) :
    component (v t) (v i)=0 := by
  rcases off with hi|hi
  · simp [old i hi,component]
  · exact component_zero (band t i hi)

theorem next_band {v : ℕ → E} {t N : ℕ} (old : ∀ i<t, v i=0)
    (band : ∀ i j, i+N≤j → ⟪v i,v j⟫_ℝ=0) (i j : ℕ) (h : i+N≤j) :
    ⟪residual (v t) (v i),residual (v t) (v j)⟫_ℝ=0 := by
  have eq := split (v t) (v i) (v j)
  rw [band i j h] at eq
  by_cases hi : i<t
  · rw [pivot_column old band (Or.inl hi),zero_mul,zero_add] at eq
    exact eq.symm
  · rw [pivot_column old band (Or.inr (by omega : t+N≤j)),mul_zero,zero_add] at eq
    exact eq.symm

end Green42BandedGramReduction
