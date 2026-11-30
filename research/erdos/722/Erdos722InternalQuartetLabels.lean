import Erdos722FoldedReciprocalCharts

/-! The two elementary symmetric coefficients controlling internal labels. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset
variable {K : Type*} [Field K] [CharP K 2]

def firstCoeff (a b c d : K) := a+b+c+d

def secondCoeff (a b c d : K) := a*b+a*c+a*d+b*c+b*d+c*d

omit [CharP K 2] in
private theorem reciprocal_triple {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x⁻¹ + y⁻¹ + z⁻¹ = 0 ↔ x*y + x*z + y*z = 0 := by
  have he : (x⁻¹ + y⁻¹ + z⁻¹)*(x*y*z) = x*y + x*z + y*z := by
    field_simp
    ring
  rw [← he, mul_eq_zero, or_iff_left (mul_ne_zero (mul_ne_zero hx hy) hz)]

private theorem first_internal [DecidableEq K] [Fintype K] (a b c d : K)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset K) ∈ row (↑a : OnePoint K) ↔ secondCoeff a b c d = a*firstCoeff a b c d := by
  rw [mem_row]
  have hc : ({a,b,c,d} : Finset K).card = 4 := by simp [hab,hac,had,hbc,hbd,hcd]
  rw [and_iff_right hc]
  change (∑ x ∈ ({a,b,c,d} : Finset K), (x-a)⁻¹) = 0 ↔ _
  simp only [sum_insert (show a ∉ ({b,c,d} : Finset K) by simp [hab,hac,had]),
    sum_insert (show b ∉ ({c,d} : Finset K) by simp [hbc,hbd]), sum_insert (show c ∉ ({d} : Finset K) by simpa using hcd),
    sum_singleton, sub_self, inv_zero, zero_add]
  rw [← add_assoc, reciprocal_triple (sub_ne_zero.mpr hab.symm)
    (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr had.symm)]
  have two : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ident : (b-a)*(c-a)+(b-a)*(d-a)+(c-a)*(d-a) = secondCoeff a b c d - a*firstCoeff a b c d := by
    unfold secondCoeff firstCoeff
    linear_combination (2*a^2-a*(b+c+d))*two
  rw [ident, sub_eq_zero]

/-- At an internal point, the label condition is a linear equation in the point. -/
theorem internal_criterion [DecidableEq K] [Fintype K] {a b c d t : K}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ht : t ∈ ({a,b,c,d} : Finset K)) :
    ({a,b,c,d} : Finset K) ∈ row (↑t : OnePoint K) ↔ secondCoeff a b c d = t*firstCoeff a b c d := by
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with ha | hb | hc | hd <;> subst t
  · exact first_internal _ _ _ _ hab hac had hbc hbd hcd
  · have eqs : ({a,b,c,d} : Finset K) = {b,a,c,d} := by ext x; simp [or_left_comm]
    rw [eqs, first_internal b a c d hab.symm hbc hbd hac had hcd]
    unfold secondCoeff firstCoeff
    ring_nf
  · have eqs : ({a,b,c,d} : Finset K) = {c,a,b,d} := by ext x; simp [or_left_comm]
    rw [eqs, first_internal c a b d hac.symm hbc.symm hcd hab had hbd]
    unfold secondCoeff firstCoeff
    ring_nf
  · have eqs : ({a,b,c,d} : Finset K) = {d,a,b,c} := by ext x; simp [or_comm,or_left_comm]
    rw [eqs, first_internal d a b c had.symm hbd.symm hcd.symm hab hac hbc]
    unfold secondCoeff firstCoeff
    ring_nf

#print axioms internal_criterion
end Erdos722.FoldedSystems
