import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Uniform point averages in a transitive family of affine tests -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset
open scoped Classical

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (moves : ∀ x y : X,∃ g : G,g • x=y)

include moves

theorem point_average (w : X → ℝ) (x : X) :
    (Fintype.card X:ℝ)*(∑ g : G,w (g • x))=(Fintype.card G:ℝ)*∑ y : X,w y := by
  have same (y : X) : (∑ g : G,w (g • x))=∑ g : G,w (g • y) := by
    obtain ⟨h,rfl⟩ := moves x y
    simp only [←mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight h) (fun g : G => w (g • x))).symm
  have inner (g : G) : (∑ y : X,w (g • y))=∑ y : X,w y := Equiv.sum_comp (MulAction.toPerm g) w
  calc
    _ = ∑ _y : X,∑ g : G,w (g • x) := by simp [nsmul_eq_mul]
    _ = ∑ y : X,∑ g : G,w (g • y) := sum_congr rfl fun y _ => same y
    _ = ∑ g : G,∑ y : X,w (g • y) := sum_comm
    _ = _ := by simp only [inner,sum_const,card_univ,nsmul_eq_mul]

theorem subfamily_average {J : Type*} [Fintype J] [Nonempty X] (w : X → ℝ) (f : J → X) :
    (∑ g : G,∑ j : J,w (g • f j))=
    (Fintype.card G:ℝ)*((Fintype.card J:ℝ)/(Fintype.card X:ℝ)*∑ y : X,w y) := by
  have pos : (0:ℝ)< Fintype.card X := by exact_mod_cast Fintype.card_pos (α:=X)
  have all := sum_congr (s₁:=(univ : Finset J)) rfl (fun j _ => point_average moves w (f j))
  rw [←mul_sum,sum_comm] at all
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  field_simp [pos.ne']
  nlinarith only [all]

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.point_average
#print axioms Green51AffineCountConcentration.subfamily_average
