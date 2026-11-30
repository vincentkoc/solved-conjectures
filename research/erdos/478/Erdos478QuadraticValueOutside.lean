import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/-! An endpoint of relative degree above two escapes every nonconstant quadratic pencil. -/
namespace Erdos478.QuadraticPencils
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem quadratic_value_outside (E : IntermediateField ℚ K) {x a b : K}
    (degree : 2<(minpoly E x).natDegree) (ha : a∈E) (hb : b∈E)
    (nonconstant : a≠0 ∨ b≠0) : a*x^2+b*x∉E := by
  intro inside
  let A : E := ⟨a,ha⟩
  let B : E := ⟨b,hb⟩
  let D : E := ⟨a*x^2+b*x,inside⟩
  let f : E[X] := C A * X^2 + C B * X + C (-D)
  have pos : 0<f.natDegree := by
    by_cases hn : A=0
    · have az : a=0 := congrArg Subtype.val hn
      have nz : B≠0 := fun e => nonconstant.resolve_left (not_not.mpr az) (congrArg Subtype.val e)
      simpa only [f,hn,map_zero,zero_mul,zero_add,natDegree_linear nz] using (by decide : 0<1)
    · rw [show f.natDegree=2 from natDegree_quadratic hn]
      decide
  have van : aeval x f=0 := by
    simp only [f,map_add,map_mul,map_pow,aeval_C,aeval_X,map_neg]
    change a*x^2+b*x+ -(a*x^2+b*x)=0
    exact add_neg_cancel _
  exact degree.not_ge ((natDegree_le_of_dvd (minpoly.dvd E x van) (ne_zero_of_natDegree_gt pos)).trans
    natDegree_quadratic_le)

#print axioms quadratic_value_outside
end
end Erdos478.QuadraticPencils
