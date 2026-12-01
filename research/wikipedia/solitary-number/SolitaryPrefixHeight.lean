import SolitaryEulerPrefixGap

/-! An explicit total product bound from one rationally separated factor at every proper prefix. -/
open Finset
namespace SolitaryNumber.ClubHeight

theorem product_bound (E : Finset ℕ) (C : ℕ) (P : Finset ℕ → Prop) (empty : P ∅)
    (next : ∀ S ⊂ E, P S → ∃ q ∈ E, q ∉ S ∧ P (insert q S) ∧ q ≤ C * ∏ v ∈ S, v) :
    (∏ v ∈ E, v) ≤ C ^ (2^E.card - 1) := by
  have grow (k : ℕ) (hk : k ≤ E.card) :
      ∃ S ⊆ E, S.card=k ∧ P S ∧ (∏ v ∈ S, v) ≤ C^(2^k-1) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp,empty,by simp⟩
    | succ k ih =>
      obtain ⟨S,sub,count,valid,low⟩ := ih (by omega)
      have ne : S ≠ E := by intro eq; rw [eq] at count; omega
      obtain ⟨q,hq,fresh,valid',small⟩ := next S (ssubset_of_subset_of_ne sub ne) valid
      refine ⟨insert q S,insert_subset hq sub,by simp [fresh,count],valid',?_⟩
      rw [prod_insert fresh]
      calc
        q * ∏ v ∈ S, v ≤ (C*C^(2^k-1))*C^(2^k-1) :=
          Nat.mul_le_mul (small.trans (Nat.mul_le_mul_left _ low)) low
        _ = C^(2^(k+1)-1) := by
          have pos : 0 < 2^k := pow_pos (by decide) _
          have eq : 2^(k+1)-1=1+(2^k-1)+(2^k-1) := by rw [pow_succ]; omega
          rw [eq,pow_add,pow_add,pow_one]
  obtain ⟨S,sub,count,_,low⟩ := grow E.card le_rfl
  have eq : S=E := Finset.eq_of_subset_of_card_le sub count.ge
  simpa only [eq] using low

#print axioms SolitaryNumber.ClubHeight.product_bound
end SolitaryNumber.ClubHeight
