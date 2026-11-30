import ProthDyadicRowSieve

/-! # Covering the canonical Proth primes up to a square of a power of two -/

open Finset
namespace ProthPrime.Counting

noncomputable def primeValues (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter IsProthPrime

/-- Exponents at least t all belong to the single progression 1 modulo 2^t. -/
theorem cumulative_cover (t : ℕ) :
    (primeValues ((2^t)^2)).card ≤
      (∑ n ∈ range t, (row n (2^n)).card) + (candidates t 0 (2^t)).card := by
  classical
  let F (n : ℕ) := (row n (2^n)).image (fun k => k*2^n+1)
  let G := (candidates t 0 (2^t)).image (fun k => k*2^t+1)
  have sub : primeValues ((2^t)^2) ⊆ ((range t).biUnion F) ∪ G := by
    intro p hp
    obtain ⟨bound,pr⟩ := mem_filter.mp hp
    have hbound : p ≤ (2^t)^2 := by simpa using mem_range.mp bound
    obtain ⟨n,hn,k,hk,rfl⟩ := prime_iff_row.mp pr
    by_cases h : n < t
    · exact mem_union_left _ (mem_biUnion.mpr ⟨n,mem_range.mpr h,mem_image.mpr ⟨k,hk,rfl⟩⟩)
    · let l := k*2^(n-t)
      have eq : l*2^t=k*2^n := by
        dsimp [l];rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
      have lt : l < 2^t := by
        by_contra! hc
        have hm := Nat.mul_le_mul_right (2^t) hc
        rw [eq] at hm
        rw [pow_two] at hbound
        omega
      have hl : l ∈ candidates t 0 (2^t) :=
        mem_filter.mpr ⟨mem_range.mpr lt,by simpa [eq] using pr.1⟩
      exact mem_union_right _ (mem_image.mpr ⟨l,hl,by rw [eq]⟩)
  calc _ ≤ _ := card_le_card sub
       _ ≤ ((range t).biUnion F).card + G.card := card_union_le ..
       _ ≤ _ := Nat.add_le_add (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))) card_image_le

end ProthPrime.Counting

#print axioms ProthPrime.Counting.cumulative_cover
