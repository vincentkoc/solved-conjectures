import RudinModulusEstimates
import Mathlib.Data.Nat.GCD.BigOperators

/-! Selecting products of maximal prime powers while controlling the number of root classes. -/

set_option pp.fullNames true

open Finset RudinsConjecture.ResidueBounds

namespace RudinsConjecture.Agreement

def primary (q p : ℕ) := p ^ q.factorization p

def subproduct (q : ℕ) (S : Finset ℕ) := ∏ p ∈ S, primary q p

theorem all_factors {q : ℕ} (hq : 0 < q) : subproduct q q.primeFactors = q :=
  (Nat.prod_primeFactors_pow_factorization hq.ne').symm

theorem primary_pos {q p : ℕ} (hp : p ∈ q.primeFactors) : 0 < primary q p :=
  pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem subproduct_pos {q : ℕ} {S : Finset ℕ} (hs : S ⊆ q.primeFactors) :
    0 < subproduct q S := Finset.prod_pos (fun _ hp => primary_pos (hs hp))

theorem unitary_partition {q : ℕ} (hq : 0 < q) {S : Finset ℕ} (hs : S ⊆ q.primeFactors) :
    subproduct q S * subproduct q (q.primeFactors \ S) = q ∧
    (subproduct q S).Coprime (subproduct q (q.primeFactors \ S)) := by
  constructor
  · rw [Nat.mul_comm]
    exact (Finset.prod_sdiff hs).trans (all_factors hq)
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
    apply Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (hs hp))
      (Nat.prime_of_mem_primeFactors hr)
    rintro rfl
    exact hn hp

theorem subproduct_roots {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) (S : Finset ℕ)
    (hs : S ⊆ q.primeFactors) : (roots (subproduct q S) a).card ≤ 4^S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [subproduct] using (show (roots 1 a).card ≤ 1 from by
      simpa [roots] using Finset.card_le_card (Finset.filter_subset (fun r => r^2 ≡ a [MOD 1]) (range 1)))
  | @insert p S hp ih =>
    have hS : S ⊆ q.primeFactors := (subset_insert p S).trans hs
    have hpp := hs (mem_insert_self p S)
    have hprod : subproduct q (insert p S) = primary q p * subproduct q S := by
      simp [subproduct,hp]
    have dvd : subproduct q (insert p S) ∣ q := ⟨_,(unitary_partition hq hs).1.symm⟩
    rw [hprod] at dvd
    have hac := Nat.coprime_mul_iff_right.mp (ha.of_dvd_right dvd)
    have sep : (primary q p).Coprime (subproduct q S) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hpp)
        (Nat.prime_of_mem_primeFactors (hS hr)) (fun he => hp (he ▸ hr))
    rw [hprod,card_insert_of_notMem hp,pow_succ,Nat.mul_comm _ 4]
    exact (roots_mul_le (primary_pos hpp) (subproduct_pos hS) sep a).trans
      (Nat.mul_le_mul (prime_power_four (Nat.prime_of_mem_primeFactors hpp) _ hac.1) (ih hS))

/-- Stop when a product first reaches B; each available factor is at most B. -/
theorem crossing_subset {q B : ℕ} (hB : 1 < B) (S : Finset ℕ)
    (hs : ∀ p ∈ S, primary q p ≤ B) (cross : B ≤ subproduct q S) :
    ∃ T ⊆ S, B ≤ subproduct q T ∧ subproduct q T ≤ B^2 := by
  induction S using Finset.induction_on with
  | empty => simp [subproduct] at cross; omega
  | @insert p S hp ih =>
    by_cases h : B ≤ subproduct q S
    · obtain ⟨T,hT,hl,hu⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj)) h
      exact ⟨T,hT.trans (subset_insert p S),hl,hu⟩
    · refine ⟨insert p S,Subset.rfl,cross,?_⟩
      have eqp : subproduct q (insert p S) = primary q p * subproduct q S := by simp [subproduct,hp]
      rw [eqp,sq]
      exact Nat.mul_le_mul (hs _ (mem_insert_self _ _)) (by omega)

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.unitary_partition
#print axioms RudinsConjecture.Agreement.subproduct_roots
#print axioms RudinsConjecture.Agreement.crossing_subset
