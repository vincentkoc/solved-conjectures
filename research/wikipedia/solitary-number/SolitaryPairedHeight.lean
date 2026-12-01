import SolitaryPrefixSeparation

/-! A height bound for a separated equality of two Euler products. -/
open Finset
namespace SolitaryNumber.ClubHeight

theorem paired_product_bound {A B : ℕ} {L : Finset ℕ} {q g : ℕ → ℕ}
    (ha : 0 < A) (odd : ∀ p ∈ L, Odd p) (base : ∀ p ∈ L, 1 < p)
    (larger : ∀ p ∈ L, p < q p) (inj : Set.InjOn q L)
    (geom : ∀ p ∈ L, q p-1=(p-1)*g p) (oddq : ∀ p ∈ L, Odd (q p))
    (join : (A : ℚ)*tailProduct L=(B : ℚ)*tailProduct (L.image q)) :
    (∏ v ∈ L ∪ L.image q, v) ≤ (max A B * L.card)^(2^(L ∪ L.image q).card-1) := by
  let E := L ∪ L.image q
  apply product_bound E _ (Initial E) (by simp [Initial])
  intro S sub initial
  have nonempty := sdiff_nonempty_of_card_lt_card (card_lt_card sub)
  let t := (E\S).min' nonempty
  have mt : t ∈ E\S := min'_mem _ _
  have ht := mem_sdiff.mp mt
  have low (v : ℕ) (hv : v ∈ E) (outside : v ∉ S) : t ≤ v :=
    min'_le _ _ (mem_sdiff.mpr ⟨hv,outside⟩)
  have pos (v : ℕ) (hv : v ∈ E) : 0 < v := by
    rcases mem_union.mp hv with h|h
    · exact (base v h).le
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (Nat.zero_le p).trans_lt (larger p hp)
  refine ⟨t,ht.1,ht.2,?_,?_⟩
  · intro x hx y hy le
    rcases mem_insert.mp hx with rfl|h
    · by_cases h : y ∈ S
      · exact mem_insert_of_mem h
      · exact mem_insert.mpr (Or.inl (le_antisymm le (low y hy h)))
    · exact mem_insert_of_mem (initial x h y hy le)
  · have ne := prefix_ne ha odd base larger inj geom oddq join sub initial
    have relation := tail_join S L (L.image q) A B (fun v hv => pos v (sub.1 hv)) join
    have gap := next_factor_le _ _ t _ _ (pos t ht.1) ne
      (fun v hv => low v (mem_union_left _ (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2)
      (fun v hv => low v (mem_union_right _ (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2) relation
    apply gap.trans
    apply max_le
    · calc
        _ ≤ (max A B * ∏ v ∈ S,v)*L.card := Nat.mul_le_mul
          (Nat.mul_le_mul (le_max_left ..) (scale_le ..)) (card_le_card sdiff_subset)
        _ = _ := by ring
    · calc
        _ ≤ (max A B * ∏ v ∈ S,v)*L.card := Nat.mul_le_mul
          (Nat.mul_le_mul (le_max_right ..) (scale_le ..))
          ((card_le_card sdiff_subset).trans card_image_le)
        _ = _ := by ring

#print axioms SolitaryNumber.ClubHeight.paired_product_bound
end SolitaryNumber.ClubHeight
