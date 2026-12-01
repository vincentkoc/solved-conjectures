import RudinUnitaryDivisors

/-! Choosing a unitary divisor with boundedly many prime factors or else a polynomial-size divisor. -/

set_option pp.fullNames true

open Finset

namespace RudinsConjecture.Agreement

theorem select_primary_divisor {q B t k : ℕ} (hq : 0 < q) (hB : 1 < B)
    (ht : 0 < t) (htB : t < B) (large : B ≤ q) (enough : B ≤ (t+1)^k) :
    ∃ S ⊆ q.primeFactors, B ≤ subproduct q S ∧
      (S.card ≤ k ∨ (subproduct q S ≤ B^2 ∧ q ≤ B * t^(t+1))) := by
  classical
  let H := q.primeFactors.filter (fun p => t < primary q p)
  have hs : H ⊆ q.primeFactors := filter_subset _ _
  by_cases hb : B ≤ subproduct q H
  · by_cases hc : H.card ≤ k
    · exact ⟨H,hs,hb,Or.inl hc⟩
    · obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show k ≤ H.card by omega)
      refine ⟨S,sub.trans hs,?_,Or.inl card.le⟩
      calc
        B ≤ (t+1)^S.card := by simpa only [card] using enough
        _ = ∏ _p ∈ S, (t+1) := by simp
        _ ≤ subproduct q S := prod_le_prod' (fun p hp => (mem_filter.mp (sub hp)).2)
  · have unbounded (p) (hp : p ∈ q.primeFactors) : primary q p < B := by
      by_contra! big
      by_cases member : p∈H
      · have dv : primary q p ∣ subproduct q H := Finset.dvd_prod_of_mem _ member
        exact hb (big.trans (Nat.le_of_dvd (subproduct_pos hs) dv))
      · have le : primary q p ≤ t := by
          by_contra! larger
          exact member (mem_filter.mpr ⟨hp,larger⟩)
        omega
    obtain ⟨S,sub,lo,hi⟩ := crossing_subset hB q.primeFactors
      (fun p hp => (unbounded p hp).le) (by rw [all_factors hq]; exact large)
    refine ⟨S,sub,lo,Or.inr ⟨hi,?_⟩⟩
    let T := q.primeFactors \ H
    have small (p) (hp : p ∈ T) : primary q p ≤ t := by
      obtain ⟨mem,absent⟩ := mem_sdiff.mp hp
      by_contra! larger
      exact absent (mem_filter.mpr ⟨mem,larger⟩)
    have range_bound : T ⊆ range (t+1) := by
      intro p hp
      have hq' := (mem_sdiff.mp hp).1
      have hf := (Nat.prime_of_mem_primeFactors hq').factorization_pos_of_dvd hq.ne'
        (Nat.dvd_of_mem_primeFactors hq')
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hf.ne' p).trans (small p hp)))
    have cnt : T.card ≤ t+1 := by simpa only [card_range] using card_le_card range_bound
    have bound : subproduct q T ≤ t^(t+1) := calc
      _ ≤ ∏ _p ∈ T, t := prod_le_prod' small
      _ = t^T.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right ht cnt
    exact (unitary_partition hq hs).1.symm.le.trans (Nat.mul_le_mul (by omega) bound)

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.select_primary_divisor
