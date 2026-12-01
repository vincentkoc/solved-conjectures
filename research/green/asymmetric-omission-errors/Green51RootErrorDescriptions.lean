import Green51CubeCoverageDeviation

/-! # Counting masks within a given number of edits of a short sumset root -/

open scoped Pointwise

open Finset Green53BasisHoles
open scoped Classical Pointwise BigOperators symmDiff

namespace Green51MaskApproximation

noncomputable def close_masks (n d k e : ℕ) : Finset (Finset (Cube n)) := by
  classical
  exact (((univ : Finset (Cube n)).erase 0).powersetCard d).filter fun D =>
    ∃ W : Finset (Cube n), W.card ≤ k ∧ (((W+W)ᶜ) ∆ D).card ≤ e

theorem count_close (n d k e : ℕ) :
    (close_masks n d k e).card ≤
      (∑ j ∈ range (k+1),(almost_full n j (d+e)).card) *
        (∑ i ∈ range (e+1),(Fintype.card (Cube n)).choose i) := by
  classical
  let A := (range (k+1)).biUnion (fun j => almost_full n j (d+e))
  let E := (range (e+1)).biUnion (fun i => (univ : Finset (Cube n)).powersetCard i)
  let decode (w : Finset (Cube n) × Finset (Cube n)) := ((w.1+w.1)ᶜ) ∆ w.2
  have cover : close_masks n d k e ⊆ (A ×ˢ E).image decode := by
    intro D h
    obtain ⟨hm,W,short,err⟩ := mem_filter.mp h
    have cd := (mem_powersetCard.mp hm).2
    let M := (W+W)ᶜ
    let X := M ∆ D
    have xm : M ∆ X=D := symmDiff_symmDiff_cancel_left _ _
    have inv : D ∆ X=M := by rw [←xm,symmDiff_symmDiff_cancel_right]
    have enough : M.card ≤ d+e := by
      calc _ = (D ∆ X).card := by rw [inv]
           _ ≤ D.card+X.card := (card_le_card symmDiff_subset_union).trans (card_union_le ..)
           _ ≤ d+e := cd ▸ Nat.add_le_add_left err _
    have sample : W ∈ A := mem_biUnion.mpr ⟨W.card,mem_range.mpr (by omega),mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,enough⟩⟩
    have ee : X ∈ E := mem_biUnion.mpr ⟨X.card,mem_range.mpr (Nat.lt_succ_of_le err),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    exact mem_image.mpr ⟨(W,X),mem_product.mpr ⟨sample,ee⟩,xm⟩
  calc _ ≤ ((A ×ˢ E).image decode).card := card_le_card cover
       _ ≤ (A ×ˢ E).card := card_image_le
       _ = A.card*E.card := card_product _ _
       _ ≤ _ := Nat.mul_le_mul (card_biUnion_le ..) (by simpa [card_powersetCard,E] using
          (show E.card ≤ ∑ i ∈ range (e+1),((univ : Finset (Cube n)).powersetCard i).card from card_biUnion_le ..))

end Green51MaskApproximation

#print axioms Green51MaskApproximation.count_close
