import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Two integer coordinates for a fourth root of unity centered at one. -/

set_option pp.fullNames true

namespace ButsonHadamardMatrix.ImaginarySupport

open Complex

theorem fourth_values {z : ℂ} (h : z^4=1) : z=1 ∨ z=-1 ∨ z=I ∨ z=-I := by
  have sq : (z^2)^2=1 := by simpa only [←pow_mul] using h
  rcases sq_eq_one_iff.mp sq with plus|minus
  · rcases sq_eq_one_iff.mp plus with p|m
    · exact Or.inl p
    · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (minus.trans Complex.I_sq.symm)))

noncomputable def leftBit (z : ℂ) : ℤ := if z=-1 ∨ z=I then 1 else 0

noncomputable def rightBit (z : ℂ) : ℤ := if z=-1 ∨ z=-I then 1 else 0

/-- Reduction of the two integer coordinates records exactly the imaginary entries. -/
theorem bit_support {z : ℂ} (h : z^4=1) :
    ((leftBit z+rightBit z:ℤ):ZMod 2) = if z.im=0 then 0 else 1 := by
  rcases fourth_values h with rfl|rfl|rfl|rfl <;>
    norm_num [leftBit,rightBit,Complex.ext_iff]
  decide

/-- The Hermitian product of two centered phases has integral real and imaginary
parts divisible by two. Their halves together give the binary support pairing. -/
theorem centered_product {z w : ℂ} (hz : z^4=1) (hw : w^4=1) :
    (z-1)*star (w-1) =
      2*((leftBit z*leftBit w+rightBit z*rightBit w:ℤ):ℂ) +
      2*((rightBit z*leftBit w-leftBit z*rightBit w:ℤ):ℂ)*I := by
  rcases fourth_values hz with rfl|rfl|rfl|rfl <;>
    rcases fourth_values hw with rfl|rfl|rfl|rfl <;>
    apply Complex.ext <;>
    norm_num [leftBit,rightBit,Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.add_re,Complex.add_im,Complex.star_def]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.bit_support
#print axioms ButsonHadamardMatrix.ImaginarySupport.centered_product
