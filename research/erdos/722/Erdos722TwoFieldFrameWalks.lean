import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Reparametrizing a pair of distinct points within an affine subfield line
changes the origin by a scalar translation and the direction by a scalar unit. -/
namespace Erdos722.CompositumPencils
variable {K : Type*} [Field K]

inductive Walk (E F : Subfield K) (x u : K) : K → K → Prop
  | refl : Walk E F x u x u
  | shift {y v a : K} : Walk E F x u y v → (a∈E ∨ a∈F) → Walk E F x u (y+v*a) v
  | scale {y v a : K} : Walk E F x u y v → (a∈E ∨ a∈F) → a≠0 → Walk E F x u y (v*a)

theorem Walk.append {E F : Subfield K} {x u y v z w : K}
    (first : Walk E F x u y v) (second : Walk E F y v z w) : Walk E F x u z w := by
  induction second with
  | refl => exact first
  | shift _ ha ih => exact ih.shift ha
  | scale _ ha ne ih => exact ih.scale ha ne

def shifts (E F : Subfield K) (a : K) : Prop := ∀ x u : K,Walk E F x u (x+u*a) u

theorem shift_zero (E F : Subfield K) : shifts E F 0 := fun x u ↦ by simpa using (Walk.refl : Walk E F x u x u)

theorem shift_one (E F : Subfield K) : shifts E F 1 := fun x u ↦ ((Walk.refl : Walk E F x u x u)).shift (Or.inl E.one_mem)

theorem shift_add {E F : Subfield K} {a b : K} (ha : shifts E F a) (hb : shifts E F b) :
    shifts E F (a+b) := by
  intro x u
  simpa only [mul_add,add_assoc] using (ha x u).append (hb (x+u*a) u)

theorem shift_scalar {E F : Subfield K} {a b : K} (ha : a∈E ∨ a∈F) (hb : shifts E F b) :
    shifts E F (a*b) := by
  by_cases zero : a=0
  · simpa [zero] using shift_zero E F
  have hi : a⁻¹∈E ∨ a⁻¹∈F := ha.imp E.inv_mem F.inv_mem
  intro x u
  have h := (((Walk.refl : Walk E F x u x u)).scale ha zero).append (hb x (u*a))
  simpa only [mul_assoc,mul_inv_cancel₀ zero,mul_one] using h.scale hi (inv_ne_zero zero)

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.Walk
#print axioms Erdos722.CompositumPencils.Walk.append
#print axioms Erdos722.CompositumPencils.shifts
#print axioms Erdos722.CompositumPencils.shift_zero
#print axioms Erdos722.CompositumPencils.shift_one
#print axioms Erdos722.CompositumPencils.shift_add
#print axioms Erdos722.CompositumPencils.shift_scalar
