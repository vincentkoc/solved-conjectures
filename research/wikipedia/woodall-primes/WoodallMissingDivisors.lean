import WoodallProgressionDistribution
import WoodallThinModuli

/-! # Frequencies of indices avoiding one finite set of odd prime divisors -/

open Finset Filter
open scoped Topology
namespace WoodallPrimes.ResidueDistribution

def forbidden (D : ℕ) : Finset Nat.Primes :=
  (2*D).primeFactors.subtype Nat.Prime

theorem coprime_modulus {D : ℕ} (hD : 0 < D) {P : Finset Nat.Primes}
    (hP : Disjoint P (forbidden D)) : Nat.Coprime (2*D) (modulus P) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply p.prop.coprime_iff_not_dvd.mpr
  intro h
  have hh : (p:ℕ) ∈ (2*D).primeFactors := Nat.mem_primeFactors.mpr ⟨p.prop,h,by positivity⟩
  apply Finset.disjoint_left.mp hP hp
  exact Finset.mem_subtype.mpr hh

noncomputable def units (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.map ⟨fun u : (ZMod m)ˣ => (u:ZMod m),Units.val_injective⟩

theorem mem_units {m : ℕ} [NeZero m] (x : ZMod m) : x ∈ units m ↔ IsUnit x := by
  classical
  simp only [units,Finset.mem_map,Finset.mem_univ,true_and]
  rfl

theorem card_units (m : ℕ) [NeZero m] : (units m).card=m.totient := by
  simp [units,ZMod.card_units_eq_totient]

def missing (P : Finset Nat.Primes) (D A N : ℕ) :=
  (range N).filter (fun i => ∀ p ∈ P, ¬ (p:ℕ) ∣ woodall (D*i+A))

theorem missing_eq {P : Finset Nat.Primes} [NeZero (modulus P)] (D A N : ℕ) :
    (missing P D A N).card = progressionHits (modulus P) D A N (units (modulus P)) := by
  unfold missing progressionHits
  congr 1
  apply filter_congr
  intro i _
  rw [mem_units,ZMod.isUnit_iff_coprime,modulus,Nat.coprime_prod_right_iff]
  exact forall_congr' fun p => forall_congr' fun _ =>
    (p.prop.coprime_iff_not_dvd.symm.trans Nat.coprime_comm)

theorem missing_density {D : ℕ} (hD : 0 < D) {P : Finset Nat.Primes}
    (hP : Disjoint P (forbidden D)) (A : ℕ → ℕ) (hA : ∀ N, 0 < A N) :
    Tendsto (fun N : ℕ => ((missing P D (A N) N).card:ℝ)/N) atTop
      (𝓝 (((modulus P).totient:ℝ)/modulus P)) := by
  have : NeZero (modulus P) := ⟨(modulus_pos P).ne'⟩
  have h := coprime_modulus hD hP
  have hh := uniform_progression_density (Nat.coprime_mul_iff_left.mp h).2
    (Nat.coprime_mul_iff_left.mp h).1 (units (modulus P)) A hA
  simpa only [missing_eq,card_units] using hh

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.coprime_modulus
#print axioms WoodallPrimes.ResidueDistribution.mem_units
#print axioms WoodallPrimes.ResidueDistribution.card_units
#print axioms WoodallPrimes.ResidueDistribution.missing_eq
#print axioms WoodallPrimes.ResidueDistribution.missing_density
