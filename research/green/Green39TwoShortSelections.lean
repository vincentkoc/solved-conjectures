import Green39ShortSelections

/-! # Two short subsets supporting every map in a family with bounded fibres -/

open Finset Green39ShortSelections
open scoped Classical

namespace Green39TwoShortSelections

theorem select_two {α ι : Type*} [DecidableEq α] (S T : Finset α) (I : Finset ι)
    (f : ι → α → α) (inside : ∀ i ∈ I, ∀ t ∈ S, f i t ∈ T)
    {M r s v : ℕ} (fib : ∀ i ∈ I, ∀ z ∈ T, (S.filter fun t => f i t=z).card ≤ M)
    (fit : r ≤ T.card)
    (first : I.card*(T.card.choose r)*(M*r)^s < S.card^s)
    (second : I.card*(T.card-r)^v < T.card^v) :
    ∃ U ⊆ S, ∃ V ⊆ T, U.card ≤ s ∧ V.card ≤ v ∧
      ∀ i ∈ I, ∃ u ∈ U, f i u ∈ V := by
  classical
  let J := I ×ˢ T.powersetCard r
  let B := fun w : ι×Finset α => S.filter fun t => f w.1 t ∈ w.2
  have bound (w : ι×Finset α) (hw : w ∈ J) : (B w).card ≤ M*r := by
    obtain ⟨hi,he⟩ := mem_product.mp hw
    obtain ⟨sub,ec⟩ := mem_powersetCard.mp he
    rw [←ec]
    refine card_le_mul_card_image_of_maps_to (f:=f w.1) (fun _ ht => (mem_filter.mp ht).2) M ?_
    intro z hz
    apply le_trans _ (fib _ hi z (sub hz))
    apply card_le_card
    intro t ht
    obtain ⟨inB,eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_filter.mp inB).1,eq⟩
  have cost : ∑ j ∈ J, (B j).card^s < S.card^s := by
    apply lt_of_le_of_lt (sum_le_sum fun j hj => Nat.pow_le_pow_left (bound j hj) s) ?_
    simpa [J,card_powersetCard] using first
  obtain ⟨U,ut,uc,esc⟩ := escape S J B s cost
  let Y := fun i => U.image (f i)
  have subY (i : ι) (hi : i∈I) : Y i ⊆ T := by
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact inside i hi u (ut hu)
  have big (i : ι) (hi : i∈I) : r < (Y i).card := by
    by_contra! small
    obtain ⟨E,sub,et,ec⟩ := exists_subsuperset_card_eq (subY i hi) small fit
    obtain ⟨u,hu,out⟩ := esc (i,E) (mem_product.mpr ⟨hi,mem_powersetCard.mpr ⟨et,ec⟩⟩)
    exact out (mem_filter.mpr ⟨ut hu,sub (mem_image_of_mem _ hu)⟩)
  have cost' : ∑ i ∈ I, (T \ Y i).card^v < T.card^v := by
    apply lt_of_le_of_lt (sum_le_sum fun i hi => Nat.pow_le_pow_left (show (T \ Y i).card ≤ T.card-r by
      rw [card_sdiff_of_subset (subY i hi)];exact Nat.sub_le_sub_left (big i hi).le _) v) ?_
    simpa using second
  obtain ⟨V,vt,vc,hits⟩ := escape T I (fun i => T \ Y i) v cost'
  refine ⟨U,ut,V,vt,uc,vc,?_⟩
  intro i hi
  obtain ⟨z,hz,inY⟩ := hits i hi
  have zy : z∈Y i := by by_contra h;exact inY (mem_sdiff.mpr ⟨vt hz,h⟩)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp zy
  exact ⟨u,hu,hz⟩

#print axioms select_two

end Green39TwoShortSelections
