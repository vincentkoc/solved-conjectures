import FormalConjectures.Wikipedia.WieferichPrime
import Mathlib.NumberTheory.Multiplicity

/-! A full set of Wieferich lifts for nonzero residues at each prime. -/
namespace WieferichPrime.BaseDensity
open Finset

def lifts (p : ℕ) : Finset ℕ := (Ico 1 p).image (fun t => t^p % p^2)

theorem fermat_residue (hp : p.Prime) (t : ℕ) : t^p ≡ t [MOD p] := by
  have hi := Int.ModEq.pow_prime_eq_self hp (t:ℤ)
  exact Int.natCast_modEq_iff.mp (by simpa using hi)

theorem reduce_lift (hp : p.Prime) {t : ℕ} (ht : t<p) : (t^p % p^2)%p=t := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by decide))]
  exact Eq.trans (fermat_residue hp t) (Nat.mod_eq_of_lt ht)

theorem lifts_card (hp : p.Prime) : (lifts p).card = p-1 := by
  rw [lifts,card_image_of_injOn,Nat.card_Ico]
  intro i hi j hj he
  simpa [reduce_lift hp (mem_Ico.mp hi).2,reduce_lift hp (mem_Ico.mp hj).2] using congrArg (· % p) he

theorem lift_is_wieferich (hp : p.Prime) {a : ℕ} (ha : a % p^2 ∈ lifts p) :
    IsWieferichPrimeBase a p := by
  obtain ⟨t,ht,e⟩ := mem_image.mp ha
  have ht' := mem_Ico.mp ht
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht'.1 ht'.2)
  apply IsWieferichPrimeBase.of_pow_modEq hp
  have eqn : a ≡ t^p [MOD p^2] := e.symm
  have tot := Nat.ModEq.pow_totient (cop.symm.pow_right 2)
  exact (eqn.pow _).trans (by simpa [←pow_mul,Nat.totient_prime_pow_succ hp 1] using tot)

#print axioms WieferichPrime.BaseDensity.fermat_residue
#print axioms WieferichPrime.BaseDensity.reduce_lift
#print axioms WieferichPrime.BaseDensity.lifts_card
#print axioms WieferichPrime.BaseDensity.lift_is_wieferich
end WieferichPrime.BaseDensity
