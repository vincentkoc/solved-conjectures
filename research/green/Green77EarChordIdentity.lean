import Green77ChordTurnPerimeter
import FormalConjectures.ErdosProblems.«507»

/-! The squared area of three successive vertices in terms of the two
edge lengths and the chord between their unit directions. -/

open Finset EuclideanGeometry Green77ChordTurnPerimeter
open scoped RealInnerProductSpace EuclideanGeometry

namespace Green77EarChordIdentity

theorem unit_area (u v : ℝ²) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (positiveOrientation.areaForm u v)^2=‖u-v‖^2*(1-‖u-v‖^2/4) := by
  have h := positiveOrientation.inner_sq_add_areaForm_sq u v
  rw [hu,hv] at h
  rw [norm_sub_sq_real,hu,hv]
  nlinarith only [h]

theorem ear (a b c : ℝ²) :
    2*triangle_area c a b = positiveOrientation.areaForm (b-a) (c-b) := by
  unfold triangle_area
  simp only [vsub_eq_sub]
  rw [show a-b=-(b-a) by abel,map_neg,positiveOrientation.areaForm_swap (c-b) (b-a)]
  ring

theorem scale (x y : ℝ²) : positiveOrientation.areaForm x y =
    ‖x‖*‖y‖*positiveOrientation.areaForm (NormedSpace.normalize x) (NormedSpace.normalize y) := by
  calc
    _ = positiveOrientation.areaForm (‖x‖ • NormedSpace.normalize x) (‖y‖ • NormedSpace.normalize y) := by simp
    _ = _ := by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]; ring

variable {ι : Type*}

noncomputable def area (σ : Equiv.Perm ι) (p : ι → ℝ²) (i : ι) :=
  |triangle_area (p (σ i)) (p (σ.symm i)) (p i)|

theorem squared (σ : Equiv.Perm ι) (p : ι → ℝ²) (regular : ∀ i,edge σ p i≠0) (i : ι) :
    (2*area σ p i)^2 = ‖edge σ p (σ.symm i)‖^2*‖edge σ p i‖^2*
      turn σ p i^2*(1-turn σ p i^2/4) := by
  have value := ear (p (σ.symm i)) (p i) (p (σ i))
  have prev : edge σ p (σ.symm i)=p i-p (σ.symm i) := by simp [edge]
  rw [← prev,← show edge σ p i=p (σ i)-p i from rfl,scale] at value
  have unit (j : ι) : ‖dir σ p j‖=1 := NormedSpace.norm_normalize (regular j)
  have identity := unit_area _ _ (unit (σ.symm i)) (unit i)
  change (positiveOrientation.areaForm (dir σ p (σ.symm i)) (dir σ p i))^2 = _ at identity
  change 2*triangle_area (p (σ i)) (p (σ.symm i)) (p i)=
    ‖edge σ p (σ.symm i)‖*‖edge σ p i‖*positiveOrientation.areaForm (dir σ p (σ.symm i)) (dir σ p i) at value
  unfold area
  rw [mul_pow,sq_abs,← mul_pow,value,mul_pow,mul_pow,identity]
  simp only [turn,mul_assoc]

end Green77EarChordIdentity
