import Green45MovedResidueDebt

/-! # An elementary lower recurrence for integers with few distinct prime factors -/

namespace Green45AlmostPrimeRecurrence

open Finset

def witnesses (r X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun m => m.primeFactors.card ≤ r

theorem primes_subset (X : ℕ) : X.primesLE ⊆ witnesses 1 X := by
  intro p hp
  obtain ⟨bound,pr⟩ := Nat.mem_primesLE.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,bound⟩,by simp [pr.primeFactors]⟩

/-- Adjoin one small prime. A target with at most r+1 prime divisors has at
most r+1 possible predecessors, regardless of the exponents. -/
theorem adjoin_prime (r B X : ℕ) :
    ∑ p ∈ B.primesLE, (witnesses r (X/p)).card ≤
      (witnesses (r+1) X).card*(r+1) := by
  calc
    _ ≤ ∑ p ∈ B.primesLE, ((witnesses (r+1) X).filter fun m => p ∣ m).card := by
      apply sum_le_sum
      intro p hp
      have pr := (Nat.mem_primesLE.mp hp).2
      apply card_le_card_of_injOn (p*·) _ (mul_right_injective₀ pr.ne_zero).injOn
      intro m hm
      obtain ⟨mem,lim⟩ := mem_filter.mp hm
      obtain ⟨mp,fit⟩ := mem_Icc.mp mem
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pr.pos mp,?_⟩,?_⟩,dvd_mul_right p m⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pr.pos).mp fit
      · rw [Nat.primeFactors_mul pr.ne_zero (by omega),pr.primeFactors]
        have h := card_union_le ({p} : Finset ℕ) m.primeFactors
        simp only [card_singleton] at h
        omega
    _ = ∑ m ∈ witnesses (r+1) X, (B.primesLE.filter fun p => p ∣ m).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _m ∈ witnesses (r+1) X, (r+1) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨mem,lim⟩ := mem_filter.mp hm
      refine (card_le_card ?_).trans lim
      intro p hp
      obtain ⟨pr,dv⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp pr).2,dv,
        Nat.ne_of_gt (mem_Icc.mp mem).1⟩
    _ = _ := by simp

/-- The witnesses with at most h−1 prime factors each contribute at least one
unit of shortfall. -/
theorem witnesses_le_capacity {h N D X : ℕ} {a : ℕ → ℕ}
    (cover : Green45MovedResidueDebt.Covers (h+1) N a)
    (avoid : ∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p])
    (pos : 0 < D) (fit : D*X ≤ N) :
    (witnesses h X).card ≤ ∑ p ∈ Green45MovedResidueDebt.moved N D a, (X/p+1) := by
  refine le_trans ?_ (Green45MovedResidueDebt.capacity (S := witnesses h X) cover avoid pos fit (filter_subset ..))
  calc
    _ = ∑ _m ∈ witnesses h X, 1 := by simp
    _ ≤ ∑ m ∈ witnesses h X, (h+1-m.primeFactors.card) := by
      apply sum_le_sum
      intro m hm
      have lower := (mem_filter.mp hm).2
      omega

end Green45AlmostPrimeRecurrence

#print axioms Green45AlmostPrimeRecurrence.witnesses
#print axioms Green45AlmostPrimeRecurrence.primes_subset
#print axioms Green45AlmostPrimeRecurrence.adjoin_prime
#print axioms Green45AlmostPrimeRecurrence.witnesses_le_capacity
