import Mathlib

/-! A positive integer that exceeds the product of its pairwise gcds has
a prime valuation larger than the combined valuations at all other sites. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset

theorem gcd_product_dvd {ι : Type*} (x : ℕ) (S : Finset ι) (f : ι → ℕ) :
    Nat.gcd x (∏ j∈S,f j) ∣ ∏ j∈S,Nat.gcd x (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (gcd_mul_dvd_mul_gcd x _ _).trans (Nat.mul_dvd_mul_left _ ih)

theorem dominant_prime {ι : Type*} (x : ℕ) (S : Finset ι) (f : ι → ℕ)
    (pos : 0<x) (npos : ∀ i∈S,0<f i) (large : (∏ j∈S,Nat.gcd x (f j))<x) :
    ∃ p : ℕ, p.Prime ∧ (∑ j∈S,(f j).factorization p)<x.factorization p := by
  have prodpos := prod_pos npos
  have no : ¬x∣(∏ j∈S,f j) := by
    intro div
    have d := gcd_product_dvd x S f
    rw [Nat.gcd_eq_left div] at d
    exact large.not_ge (Nat.le_of_dvd (prod_pos fun i hi => Nat.gcd_pos_of_pos_left _ pos) d)
  rw [←Nat.factorization_le_iff_dvd pos.ne' prodpos.ne'] at no
  obtain ⟨p,hp⟩ := not_forall.mp no
  have lt := lt_of_not_ge hp
  have pr : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime x bad] at lt
    omega
  refine ⟨p,pr,?_⟩
  simpa only [Nat.factorization_prod_apply (fun i hi => (npos i hi).ne')] using lt

#print axioms gcd_product_dvd
#print axioms dominant_prime
end Arxiv.«2211.10788».WindowValuations
