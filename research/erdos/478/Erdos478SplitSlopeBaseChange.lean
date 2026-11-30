import Erdos478CenteredGapSlopes
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Descend the two ternary derivative products to an arbitrary splitting
field, without assuming that field already contains a square root of minus one. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

theorem map_root_slopes {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {f : K[X]} (split : f.Splits) :
    φ ((f.roots.map (fun a => f.derivative.eval a)).prod) =
    ((f.map φ).roots.map (fun a => (f.map φ).derivative.eval a)).prod := by
  rw [split.roots_map_of_injective φ.injective, derivative_map, map_multiset_prod]
  simp [Multiset.map_map]

variable {K : Type*} [Field K] [CharP K 3]

theorem first_slopes_descend {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) (m : ℕ) (even : Even (m + 1))
    (form : f = X * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      if (m + 1) % 3 = 1 then -1 else 1 := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) zero_lt_two
  have e : f.map φ = X * ternaryCore ^ (m + 1) - 1 := by simp [form, ternaryCore]
  have h := centered_first_slopes (split.map φ) (monic.map φ) (by simpa using odd) hi m even e
  rw [← map_root_slopes φ split] at h
  apply φ.injective
  split_ifs at h ⊢ <;> simpa using h

theorem second_slopes_descend {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) (m : ℕ) (parity : Odd (m + 1))
    (form : f = (X ^ 2 - 1) * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      -(if (m + 1) % 3 = 1 then -1 else 1) := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) zero_lt_two
  have e : f.map φ = (X ^ 2 - 1) * ternaryCore ^ (m + 1) - 1 := by simp [form, ternaryCore]
  have h := centered_second_slopes (split.map φ) (monic.map φ) (by simpa using odd) hi m parity e
  rw [← map_root_slopes φ split] at h
  apply φ.injective
  split_ifs at h ⊢ <;> simpa using h

#print axioms map_root_slopes
#print axioms first_slopes_descend
#print axioms second_slopes_descend
end
end Erdos478.PrimeLengthSieve
