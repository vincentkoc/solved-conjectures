import Mathlib

/-! # Simultaneous cyclotomic divisors of an integral frequency mask

The evaluation at one is the elementary prime-power counting argument used
in the tiling conditions of Coven and Meyerowitz. We keep multiplicities.
-/

open Polynomial

namespace Green82CyclotomicBudget

theorem distinct {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m≠n) :
    IsRelPrime (cyclotomic m ℤ) (cyclotomic n ℤ) := by
  apply (cyclotomic.irreducible hm).isRelPrime_iff_not_dvd.2
  intro h
  apply hd
  exact cyclotomic_injective (eq_of_monic_of_associated (cyclotomic.monic m ℤ)
    (cyclotomic.monic n ℤ) ((cyclotomic.irreducible hm).associated_of_dvd
    (cyclotomic.irreducible hn) h))

theorem combine {E : Finset ℕ} {v : ℕ → ℕ} {P : ℤ[X]}
    (hp : ∀ q ∈ E, 0 < q) (hd : ∀ q ∈ E, (cyclotomic q ℤ)^(v q) ∣ P) :
    (∏ q ∈ E, (cyclotomic q ℤ)^(v q)) ∣ P := by
  refine Finset.prod_dvd_of_isRelPrime ?_ hd
  exact fun _ hi _ hj h => (distinct (hp _ hi) (hp _ hj) h).pow

theorem eval_cost {E : Finset ℕ} {v prime exponent : ℕ → ℕ} {P : ℤ[X]}
    (hE : ∀ q ∈ E, (prime q).Prime ∧ q=(prime q)^(exponent q+1))
    (hd : ∀ q ∈ E, (cyclotomic q ℤ)^(v q) ∣ P) :
    ((∏ q ∈ E, (prime q)^(v q) : ℕ) : ℤ) ∣ P.eval 1 := by
  have hp (q) (hq : q ∈ E) : 0<q := by
    obtain ⟨hp,h⟩ := hE _ hq
    rw [h]
    exact pow_pos hp.pos _
  have h := Polynomial.eval_dvd (x:=1) (combine hp hd)
  rw [eval_prod] at h
  push_cast
  convert h using 1
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨hp,he⟩ := hE q hq
  let _ : Fact (prime q).Prime := ⟨hp⟩
  rw [eval_pow]
  have hv := congrArg (fun j => (cyclotomic j ℤ).eval 1) he
  exact congrArg (fun x : ℤ => x^(v q)) (hv.trans (eval_one_cyclotomic_prime_pow (R:=ℤ) (p:=prime q) (exponent q))).symm

#print axioms eval_cost
end Green82CyclotomicBudget
