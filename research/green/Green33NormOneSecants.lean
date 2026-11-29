import Mathlib

/-! Norm-one secants in a quadratic field plane. Fitch and Jamison discuss
the corresponding cyclic ellipse construction in §2 of their slope paper. -/

namespace Green33NormOne

variable {E : Type*} [Field E] [StarRing E]

/-- Unit-modulus label of the direction of a nonzero vector. -/
def directionLabel (v : E) := -v / star v

theorem label_mem {v : E} (hv : v≠0) : directionLabel v ∈ unitary E := by
  have hs : star v≠0 := star_ne_zero.mpr hv
  rw [Unitary.mem_iff]
  have eq : star (directionLabel v) * directionLabel v=1 := by
    simp only [directionLabel,star_div₀,star_neg,star_star]
    field_simp
  exact ⟨eq,(mul_comm ..).trans eq⟩

private lemma star_unit (u : unitary E) : star (u:E)=(u:E)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Unitary.coe_star_mul_self u)

/-- A genuine secant of the norm-one curve is labelled by the product of its endpoints. -/
theorem chord_product (u v : unitary E) (ne : u≠v) :
    directionLabel ((u:E)-v) = (u:E)*v := by
  have uv : (u:E)≠v := fun eq => ne (Subtype.ext eq)
  have hs := star_ne_zero.mpr (sub_ne_zero.mpr uv)
  apply (div_eq_iff hs).2
  rw [star_sub,star_unit,star_unit]
  have hu := Unitary.isUnit_coe (U:=u) |>.ne_zero
  have hv := Unitary.isUnit_coe (U:=v) |>.ne_zero
  field_simp
  ring

/-- Every norm-one label other than one is represented by its difference from one. -/
theorem label_of_difference (u : unitary E) (ne : (u:E)≠1) :
    directionLabel (1-(u:E))=u := by
  apply (div_eq_iff (star_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ne)))).2
  rw [star_sub,star_one,star_unit]
  have hu := Unitary.isUnit_coe (U:=u) |>.ne_zero
  field_simp
  ring

theorem label_of_skew {w : E} (ne : w≠0) (h : star w = -w) :
    directionLabel w=1 := by simp [directionLabel,h,ne]

/-- Real rescaling preserves the label, as required for projective directions. -/
theorem label_scale {a : E} (ne : a≠0) (fixed : star a=a) (v : E) :
    directionLabel (a*v)=directionLabel v := by
  simp only [directionLabel,star_mul,fixed]
  by_cases h : v=0
  · simp [h]
  have hs := star_ne_zero.mpr h
  field_simp

end Green33NormOne

#print axioms Green33NormOne.label_mem
#print axioms Green33NormOne.chord_product
#print axioms Green33NormOne.label_of_difference
#print axioms Green33NormOne.label_of_skew
#print axioms Green33NormOne.label_scale
