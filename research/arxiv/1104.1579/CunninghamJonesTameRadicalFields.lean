import CunninghamJonesTameRadicalApproximation
import Mathlib.FieldTheory.KummerExtension

/-! The odd radical of two has the expected degree over the dyadic
rationals. Inclusion in a root field of that degree is equality. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

abbrev binomial (e : ℕ) : ℚ_[2][X] := X^e-C 2

theorem radical_irreducible {e : ℕ} (odd : Odd e) : Irreducible (binomial e) := by
  apply X_pow_sub_C_irreducible_of_odd odd
  intro p pr _ b power
  have val := congrArg Padic.valuation power
  rw [Padic.valuation_pow] at val
  have vp : (2:ℚ_[2]).valuation=1 := Padic.valuation_p
  rw [vp] at val
  have dv : (p:ℤ)∣1 := ⟨_,val.symm⟩
  exact pr.not_dvd_one (by exact_mod_cast dv)

theorem radical_minpoly {e : ℕ} (odd : Odd e) {u : Dyadic} (power : u^e=2) :
    minpoly ℚ_[2] u=binomial e := by
  symm
  apply minpoly.eq_of_irreducible_of_monic (radical_irreducible odd) _ (monic_X_pow_sub_C _ odd.pos.ne')
  simp [binomial,power,map_ofNat]

theorem radical_field_eq {e : ℕ} (odd : Odd e) {u z : Dyadic} (power : u^e=2)
    (incl : u∈ℚ_[2]⟮z⟯) (degree : (minpoly ℚ_[2] z).natDegree=e) :
    ℚ_[2]⟮z⟯=ℚ_[2]⟮u⟯ := by
  have zi := Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z
  let := adjoin.finiteDimensional zi
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr incl)
  rw [adjoin.finrank (Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) u),adjoin.finrank zi,degree,radical_minpoly odd power]
  exact natDegree_X_pow_sub_C

#print axioms radical_irreducible
#print axioms radical_field_eq
end
end CunninghamChain.JonesFactorCounting.TameFields
