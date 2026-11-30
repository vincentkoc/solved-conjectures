import Mathlib
/-! Separate the area term, the smoothed oscillatory modes and a summable radial remainder. -/
noncomputable section
open Real
namespace GaussCircleProblem.GaussianBracket

theorem zero_mode_bound {I : Type*} [Zero I] [DecidableEq I] (f v g : I → ℝ)
    (sv : Summable v) (sg : Summable g) (nv : ∀ i,0 ≤ v i) (ng : ∀ i,0 ≤ g i)
    {B D m : ℝ} (pos : 0 ≤ B) (at0 : |f 0-m| ≤ D)
    (rest : ∀ i,i≠0 → |f i| ≤ B*v i+g i) :
    Summable f ∧ |(∑' i,f i)-m| ≤ D+B*(∑' i,v i)+(∑' i,g i) := by
  classical
  let r := fun i : I => if i=0 then 0 else f i
  have dom (i : I) : ‖r i‖ ≤ B*v i+g i := by
    by_cases h : i=0
    · simp only [r,h,if_pos rfl,norm_zero]
      exact add_nonneg (mul_nonneg pos (nv _)) (ng _)
    · simpa only [r,if_neg h,Real.norm_eq_abs] using rest i h
  have s := (sv.mul_left B).add sg
  have sr : Summable r := Summable.of_norm_bounded s dom
  have sf : Summable f := by
    apply ((hasSum_ite_eq (0:I) (f 0)).summable.add sr).congr
    intro i
    by_cases e : i=0 <;> simp [r,e]
  refine ⟨sf,?_⟩
  have R := tsum_of_norm_bounded s.hasSum dom
  simp only [Real.norm_eq_abs] at R
  have bound : |∑' i,r i| ≤ B*(∑' i,v i)+∑' i,g i := by
    rw [←tsum_mul_left,←(sv.mul_left B).tsum_add sg]
    exact R
  have eq : (∑' i,f i)=f 0+∑' i,r i := sf.tsum_eq_add_tsum_ite 0
  rw [eq]
  calc
    _ = |(f 0-m)+∑' i,r i| := by congr 1;ring
    _ ≤ |f 0-m|+|∑' i,r i| := abs_add_le ..
    _ ≤ _ := by linarith

#print axioms GaussCircleProblem.GaussianBracket.zero_mode_bound
end GaussCircleProblem.GaussianBracket
