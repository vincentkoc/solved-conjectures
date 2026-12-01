import Mathlib

/-! Admissibility of a finite family of linear forms in a factorial progression. -/

open Finset

namespace Erdos358Wheel

/-- For a prime larger than the number of forms, their single forbidden residues cannot cover the field. -/
theorem avoid_large_prime {ι : Type*} [Fintype ι] (a b : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hsize : Fintype.card ι < p) (ha : ∀ i, ¬ p ∣ a i) :
    ∃ n : ℕ, ∀ i, ¬ p ∣ a i*n+b i := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let bad (i : ι) : ZMod p := -(b i : ZMod p) / a i
  have hsur : ¬ Function.Surjective bad := by
    intro hh
    have := Fintype.card_le_of_surjective bad hh
    rw [ZMod.card] at this
    omega
  simp only [Function.Surjective, not_forall, not_exists] at hsur
  obtain ⟨x, hx⟩ := hsur
  refine ⟨x.val, fun i h => hx i ?_⟩
  have hh := (ZMod.natCast_eq_zero_iff (a i*x.val+b i) p).mpr h
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hh
  have ha' : (a i : ZMod p) ≠ 0 := fun h => ha i ((ZMod.natCast_eq_zero_iff _ _).mp h)
  apply (div_eq_iff ha').mpr
  linear_combination -hh

/-- Small primes avoid the product at zero, and every larger prime has a free residue. -/
theorem admissible {ι : Type*} [Fintype ι] (a b : ι → ℕ) {K : ℕ} (hsize : Fintype.card ι ≤ K)
    (hsmall : ∀ p, p.Prime → p ≤ K → ∀ i, ¬ p ∣ b i)
    (hlarge : ∀ p, p.Prime → K < p → ∀ i, ¬ p ∣ a i) :
    ∀ p, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i*n+b i) := by
  intro p hp
  have exists_avoid : ∃ n : ℕ, ∀ i, ¬ p ∣ a i*n+b i := by
    by_cases h : p ≤ K
    · exact ⟨0, fun i => by simpa using hsmall p hp h i⟩
    · exact avoid_large_prime a b hp (by omega) (hlarge p hp (by omega))
  obtain ⟨n, hn⟩ := exists_avoid
  exact ⟨n, hp.prime.not_dvd_finsetProd (fun i _ => hn i)⟩

end Erdos358Wheel

#print axioms Erdos358Wheel.admissible
