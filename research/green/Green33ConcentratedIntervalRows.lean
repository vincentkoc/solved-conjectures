import Green33UnrestrictedIntervalArms

/-! A nearly filled interval gives a translate containing most of either summand. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N : ℕ}

private theorem row_count (A B I : Finset (ZMod N)) :
    (rect A B ∩ I).card ≤ ∑ x ∈ A, (B.filter (fun y => x+y∈I)).card := by
  classical
  let F (x : ZMod N) := (B.filter (fun y => x+y∈I)).image (fun y => x+y)
  have sub : rect A B ∩ I ⊆ A.biUnion F := by
    intro z hz
    obtain ⟨pair, inside⟩ := mem_inter.mp hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp pair
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,inside⟩,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun x _ =>
    (card_image_le : (F x).card ≤ _))))

/-- The same translate contains at least 99 percent of the second input.
The interval length is at most twice the product of the input sizes. -/
theorem concentrated_row {A B : Finset (ZMod N)} {L : ℕ} (h : nearCell A B L) :
    ∃ a : ZMod N, ∃ T ⊆ B, T ⊆ cell a 1 L ∧ 99*B.card ≤ 100*T.card ∧
      2999*L ≤ 3000*(A.card*B.card) := by
  classical
  obtain ⟨len,_,c,cap,hits⟩ := h
  let I := cell c 1 L
  let row (x : ZMod N) := B.filter (fun y => x+y ∈ I)
  have total := row_count A B I
  have full : (rect A B ∩ I).card ≤ A.card*B.card :=
    (card_le_card inter_subset_left).trans (card_image_le.trans_eq (card_product ..))
  change 2999*L ≤ 3000*(rect A B ∩ I).card at hits
  have pos : 0<A.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at full
    omega
  obtain ⟨x,hx,mx⟩ := A.exists_max_image (fun z => (row z).card) (card_pos.mp pos)
  have best : (rect A B ∩ I).card ≤ A.card*(row x).card := by
    refine total.trans ?_
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (fun y (hy:y∈A) => mx y hy)
  refine ⟨c-x,row x,filter_subset ..,?_,?_,by omega⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp hy).2
    refine mem_image.mpr ⟨j,hj,?_⟩
    change c+j•(1:ZMod N)=x+y at eq
    linear_combination eq
  · apply Nat.le_of_mul_le_mul_left (show A.card*(99*B.card) ≤ A.card*(100*(row x).card) from ?_) pos
    nlinarith only [best,cap,hits]

#print axioms concentrated_row
end Green33GeometricCells
