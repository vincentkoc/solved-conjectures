import Erdos478SplitSlopeBaseChange
import Erdos478SplitSlopeSquare

/-! Six reduced residue classes modulo 36 force a square root of minus one
in every characteristic-three splitting field of the centered gap. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

def ternaryClass (k : ℕ) : Prop :=
  k % 36 = 7 ∨ k % 36 = 13 ∨ k % 36 = 17 ∨
  k % 36 = 19 ∨ k % 36 = 23 ∨ k % 36 = 29

omit [CharP K 3] in
private theorem choose_sign {k : ℕ} (odd : Odd k) : (-1 : K) ^ k.choose 2 = (-1) ^ (k / 2) := by
  have e : k - 1 = 2 * (k / 2) := by obtain ⟨a, ha⟩ := odd; omega
  have c : k.choose 2 = k * (k / 2) := by
    rw [Nat.choose_two_right, e, show k * (2 * (k / 2)) = k * (k / 2) * 2 by ring]
    simp
  rw [c, pow_mul, odd.neg_one_pow]

theorem first_center_forces_square {f : K[X]} (split : f.Splits) (monic : f.Monic)
    {k m : ℕ} (degree : f.natDegree = k) (length : k = 3 * (m + 1) + 1)
    (chosen : ternaryClass k) (form : f = X * ternaryCore ^ (m + 1) - 1) :
    ∃ z : K, z ^ 2 = -1 := by
  unfold ternaryClass at chosen
  have odd : Odd k := Nat.odd_iff.mpr (by omega)
  have even : Even (m + 1) := Nat.even_iff.mpr (by omega)
  have h := first_slopes_descend split monic (degree.symm ▸ odd) m even form
  obtain ⟨z, hz⟩ := split_derivative_product split monic
  rw [h, degree, choose_sign odd] at hz
  refine ⟨z, ?_⟩
  by_cases neg : (m + 1) % 3 = 1
  · have q : Even (k / 2) := Nat.even_iff.mpr (by omega)
    simpa [neg, q.neg_one_pow] using hz.symm
  · have q : Odd (k / 2) := Nat.odd_iff.mpr (by omega)
    simpa [neg, q.neg_one_pow] using congrArg Neg.neg hz.symm

theorem second_center_forces_square {f : K[X]} (split : f.Splits) (monic : f.Monic)
    {k m : ℕ} (degree : f.natDegree = k) (length : k = 3 * (m + 1) + 2)
    (chosen : ternaryClass k) (form : f = (X ^ 2 - 1) * ternaryCore ^ (m + 1) - 1) :
    ∃ z : K, z ^ 2 = -1 := by
  unfold ternaryClass at chosen
  have odd : Odd k := Nat.odd_iff.mpr (by omega)
  have parity : Odd (m + 1) := Nat.odd_iff.mpr (by omega)
  have h := second_slopes_descend split monic (degree.symm ▸ odd) m parity form
  obtain ⟨z, hz⟩ := split_derivative_product split monic
  rw [h, degree, choose_sign odd] at hz
  refine ⟨z, ?_⟩
  by_cases neg : (m + 1) % 3 = 1
  · have q : Odd (k / 2) := Nat.odd_iff.mpr (by omega)
    simpa [neg, q.neg_one_pow] using congrArg Neg.neg hz.symm
  · have q : Even (k / 2) := Nat.even_iff.mpr (by omega)
    simpa [neg, q.neg_one_pow] using hz.symm

#print axioms ternaryClass
#print axioms first_center_forces_square
#print axioms second_center_forces_square
end
end Erdos478.PrimeLengthSieve
