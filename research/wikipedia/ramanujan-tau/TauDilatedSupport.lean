import TauCoefficientDensity

/-! # Coefficients along multiples of a fixed integer -/

open Finset
namespace RamanujanTau.ZeroDensity

/-- The product of the restricted primes occurring to odd exponent in d. -/
noncomputable def oddFactors (P : Set ℕ) (d : ℕ) : Finset ℕ := by
  classical exact d.primeFactors.filter fun p => p ∈ P ∧ ¬ Even (d.factorization p)

noncomputable def multiplier (P : Set ℕ) (d : ℕ) : ℕ := ∏ p ∈ oddFactors P d, p

lemma prime_product_exponent (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpr := hS p (mem_insert_self _ _)
    have hs := fun a ha => hS a (mem_insert_of_mem ha)
    have hpos : 0 < ∏ p ∈ S, p := prod_pos (fun _ h => (hs _ h).pos)
    rw [prod_insert hp,Nat.factorization_mul hpr.ne_zero hpos.ne',Finsupp.add_apply,
      hpr.factorization,ih hs]
    by_cases he : q = p
    · subst q; simp [hp]
    · simp [he,Finsupp.single_eq_of_ne he]

lemma multiplier_pos (P : Set ℕ) (d : ℕ) : 0 < multiplier P d := by
  classical
  apply prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

lemma oddFactors_iff {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {d p : ℕ} (hd : 0 < d) (hp : p ∈ P) :
    p ∈ oddFactors P d ↔ ¬ Even (d.factorization p) := by
  classical
  constructor
  · intro h; exact (mem_filter.mp h).2.2
  · intro h
    have hdiv : p ∣ d := by by_contra e; exact h (by simp [Nat.factorization_eq_zero_of_not_dvd e])
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hP p hp,hdiv,hd.ne'⟩,hp,h⟩

lemma multiplier_exponent (P : Set ℕ) (d p : ℕ) :
    (multiplier P d).factorization p = if p ∈ oddFactors P d then 1 else 0 := by
  classical
  exact prime_product_exponent _ (fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1) p

/-- Multiplication by d imposes a finite set of odd exponent conditions. Removing one
copy of each affected prime restores precisely the original even conditions. -/
theorem dilation_support {P : Set ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) :
    EvenAt P (d*n) ↔ ∃ k, n = multiplier P d * k ∧ EvenAt P k := by
  classical
  have test {k : ℕ} (hk : 0 < k) :
      EvenAt P (d*(multiplier P d*k)) ↔ EvenAt P k := by
    have one (p) (hp : p ∈ P) :
        Even ((d*(multiplier P d*k)).factorization p) ↔ Even (k.factorization p) := by
      rw [Nat.factorization_mul hd.ne' (Nat.mul_pos (multiplier_pos P d) hk).ne',
        Nat.factorization_mul (multiplier_pos P d).ne' hk.ne',Finsupp.add_apply,Finsupp.add_apply,
        multiplier_exponent]
      by_cases he : Even (d.factorization p)
      · rw [if_neg (fun hm => (oddFactors_iff hP hd hp).mp hm he),zero_add,Nat.even_add]
        simp [he]
      · rw [if_pos ((oddFactors_iff hP hd hp).mpr he),Nat.even_add]
        simp [he,add_comm 1, Nat.even_add_one]
    exact ⟨fun H p hp => (one p hp).mp (H p hp),fun H p hp => (one p hp).mpr (H p hp)⟩
  constructor
  · intro H
    have hdiv : multiplier P d ∣ n := by
      apply prod_primes_dvd
      · intro p hp; exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      · intro p hp
        obtain ⟨_,hpP,ho⟩ := mem_filter.mp hp
        have he := H p hpP
        rw [Nat.factorization_mul hd.ne' hn.ne', Finsupp.add_apply,Nat.even_add] at he
        by_contra hnd
        exact ho (he.mpr (by simp [Nat.factorization_eq_zero_of_not_dvd hnd]))
    obtain ⟨k,rfl⟩ := hdiv
    have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn
    exact ⟨k,rfl,(test hk).mp H⟩
  · rintro ⟨k,rfl,hk⟩
    apply (test (k := k) (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn)).mpr hk

#print axioms RamanujanTau.ZeroDensity.prime_product_exponent
#print axioms RamanujanTau.ZeroDensity.multiplier_pos
#print axioms RamanujanTau.ZeroDensity.oddFactors_iff
#print axioms RamanujanTau.ZeroDensity.multiplier_exponent
#print axioms RamanujanTau.ZeroDensity.dilation_support
end RamanujanTau.ZeroDensity
