import SolitaryPrefixSeparation

/-! Selecting a bounded initial product followed only by large factors. -/
open Finset
namespace SolitaryNumber.ClubHeight

theorem large_tail_partition (E : Finset ℕ) (C : ℕ) :
    ∃ S ⊆ E, Initial E S ∧ (∏ v ∈ S,v) ≤ C^(2^S.card-1) ∧
      ∀ v ∈ E\S, C*(∏ p ∈ S,p) < v := by
  classical
  let good := E.powerset.filter (fun S => Initial E S ∧ (∏ v ∈ S,v) ≤ C^(2^S.card-1))
  have empty : ∅ ∈ good := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset E),by simp [Initial],by simp⟩
  obtain ⟨S,hS,maximal⟩ := Finset.exists_max_image good Finset.card ⟨∅,empty⟩
  obtain ⟨sub,ini,prod⟩ := mem_filter.mp hS
  have se := mem_powerset.mp sub
  refine ⟨S,se,ini,prod,?_⟩
  intro v hv
  by_contra! small
  have nonempty : (E\S).Nonempty := ⟨v,hv⟩
  let t := (E\S).min' nonempty
  have mt : t ∈ E\S := min'_mem _ _
  obtain ⟨inE,fresh⟩ := mem_sdiff.mp mt
  have tiny : t ≤ C*∏ p ∈ S,p := (min'_le _ v hv).trans small
  have eligible : insert t S ∈ good := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset inE se),?_,?_⟩
    · intro x hx y hy le
      rcases mem_insert.mp hx with rfl|hx
      · by_cases h : y ∈ S
        · exact mem_insert_of_mem h
        · exact mem_insert.mpr (Or.inl (le_antisymm le (min'_le _ _ (mem_sdiff.mpr ⟨hy,h⟩))))
      · exact mem_insert_of_mem (ini x hx y hy le)
    · rw [prod_insert fresh,card_insert_of_notMem fresh]
      have h0 : 0 < 2^S.card := pow_pos (by decide) _
      have ex : 2^(S.card+1)-1=1+(2^S.card-1)+(2^S.card-1) := by rw [pow_succ]; omega
      rw [ex,pow_add,pow_add,pow_one]
      exact Nat.mul_le_mul (tiny.trans (Nat.mul_le_mul_left _ prod)) prod
  have absurd := maximal _ eligible
  rw [card_insert_of_notMem fresh] at absurd
  omega

#print axioms SolitaryNumber.ClubHeight.large_tail_partition
end SolitaryNumber.ClubHeight
