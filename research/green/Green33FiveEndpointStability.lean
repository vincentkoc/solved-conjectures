import Green33FiveCyclicComplements

/-! At the three-label benchmark both the kernel basis and its additive
complement must approach their individual target sizes. -/
namespace Green33MixedKernel
open Finset
open scoped Classical Pointwise

theorem close_pair (u v τ ε : ℝ) (positive : 0 < ε) (up : 0 < u)
    (loss : 0 ≤ τ) (small : τ < ε/8) (base : 2-τ ≤ u^2) (mixed : 1 ≤ u*v)
    (budget : 2*u+v < 5*Real.sqrt 2/2+ε/8) :
    |u-Real.sqrt 2| < ε ∧ |v-Real.sqrt 2/2| < ε := by
  let h := Real.sqrt 2
  have square : h^2=2 := Real.sq_sqrt (by norm_num)
  have large : 1 ≤ h := by nlinarith only [square,Real.sqrt_nonneg 2]
  change 2*u+v < 5*h/2+ε/8 at budget
  change |u-h| < ε ∧ |v-h/2| < ε
  have lower : h-τ ≤ u := by
    by_cases smallu : u ≤ h
    · nlinarith only [base,square,mul_nonneg (sub_nonneg.mpr smallu) (show 0 ≤ h+u-1 by linarith)]
    · linarith
  have tangent : 2*h ≤ u+2*v := by
    apply le_of_mul_le_mul_left (a:=u) _ up
    nlinarith only [sq_nonneg (u-h),mixed,square]
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith

theorem finite_size_inputs (n b c : ℕ) (pos : 0 < n) (order : 2*n ≤ b^2+2)
    (coverage : n ≤ b*c) :
    0 < (b:ℝ)/Real.sqrt n ∧
    2-2/(n:ℝ) ≤ ((b:ℝ)/Real.sqrt n)^2 ∧
    1 ≤ ((b:ℝ)/Real.sqrt n)*((c:ℝ)/Real.sqrt n) := by
  have np : (0:ℝ) < n := by exact_mod_cast pos
  have bp : 0 < b := by by_contra! hz; simp [show b=0 by omega] at coverage; omega
  have root := Real.sqrt_pos.mpr np
  refine ⟨div_pos (by exact_mod_cast bp) root,?_,?_⟩
  · rw [div_pow,Real.sq_sqrt np.le,sub_le_iff_le_add,←add_div,(le_div_iff₀ np)]
    exact_mod_cast (by nlinarith only [order] : 2*n ≤ b^2+2)
  · rw [div_mul_div_comm,←sq,Real.sq_sqrt np.le,le_div_iff₀ np,one_mul]
    exact_mod_cast coverage

#print axioms close_pair
#print axioms finite_size_inputs
end Green33MixedKernel
