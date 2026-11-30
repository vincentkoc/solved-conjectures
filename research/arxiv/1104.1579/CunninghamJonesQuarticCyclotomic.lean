import CunninghamJonesQuarticResolvent
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The shift one is the fifth cyclotomic polynomial. -/
namespace CunninghamChain.QuarticGalois
open Polynomial
open scoped Cyclotomic
noncomputable section

theorem one_cyclotomic : quartic (1:ℚ)=cyclotomic 5 ℚ := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp [quartic,Finset.sum_range_succ]
  ring

theorem one_group : IsCyclic (quartic (1:ℚ)).Gal ∧ Nat.card (quartic (1:ℚ)).Gal=4 := by
  rw [one_cyclotomic]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let inst : IsCyclotomicExtension {(5:ℕ)} ℚ (CyclotomicField 5 ℚ) := CyclotomicField.isCyclotomicExtension 5 ℚ
  let e : (cyclotomic 5 ℚ).Gal ≃* (ZMod 5)ˣ := galCyclotomicEquivUnitsZMod (L:=CyclotomicField 5 ℚ) (cyclotomic.irreducible_rat (by decide : 0<5))
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, (Nat.card_congr e.toEquiv).trans ?_⟩
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  decide

#print axioms one_cyclotomic
#print axioms one_group
end
end CunninghamChain.QuarticGalois
