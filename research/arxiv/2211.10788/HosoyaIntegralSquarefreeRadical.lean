import HosoyaPrimePolynomialRoots
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Repeated factors may be removed integrally without losing a unit
root at any prime power; Gauss's lemma lifts the monic rational radical. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial
noncomputable section

theorem integral_separable_radical {f : ℤ[X]} (hm : f.Monic) :
    ∃ g : ℤ[X], g.Monic ∧ (g.map (Int.castRingHom ℚ)).Separable ∧
      g ∣ f ∧ ∃ e : ℕ, 0 < e ∧ f ∣ g^e := by
  let φ := Int.castRingHom ℚ
  have inj : Function.Injective φ := Int.cast_injective
  have fne := (hm.map φ).ne_zero
  obtain ⟨r,n,sq,dv,power⟩ := exists_squarefree_dvd_pow_of_ne_zero fne
  have rn : r ≠ 0 := fun zero => fne (zero_dvd_iff.mp (zero ▸ dv))
  let G := r * C r.leadingCoeff⁻¹
  have mon : G.Monic := monic_mul_leadingCoeff_inv rn
  have asso : Associated r G := associated_mul_unit_right _ _
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr rn))))
  have divides := asso.dvd'.trans dv
  obtain ⟨g,lift⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm divides
  have eq : g.map φ=G := by simpa [mon.leadingCoeff] using lift
  have gm : g.Monic := (Function.Injective.monic_map_iff (f:=φ) inj).mpr (eq ▸ mon)
  refine ⟨g,gm,eq ▸ PerfectField.separable_iff_squarefree.mpr (asso.squarefree_iff.mp sq),
    (map_dvd_map φ inj gm).mp (eq ▸ divides),n+1,Nat.succ_pos _,?_⟩
  apply (map_dvd_map φ inj hm).mp
  rw [Polynomial.map_pow,eq,pow_succ]
  exact (power.trans asso.pow_pow.dvd).trans (dvd_mul_right ..)

#print axioms integral_separable_radical
end
end Arxiv.«2211.10788».PrimeFibre
