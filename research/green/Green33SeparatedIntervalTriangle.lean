import Green33ConcentratedIntervalRows

/-! A much smaller part cannot be adjacent to both ends of an interval edge. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N : ℕ}

private theorem short_sum_bound (Y Z T U : Finset (ZMod N)) {a b : ZMod N} {L J : ℕ}
    (yt : T ⊆ Y) (zu : U ⊆ Z) (ys : T ⊆ cell a 1 L) (zs : U ⊆ cell b 1 J) :
    (rect Y Z).card ≤ L+J + (Y.card-T.card)*Z.card + Y.card*(Z.card-U.card) := by
  classical
  let I := cell (a+b) 1 (L+J)
  have sub : rect Y Z ⊆ I ∪ rect (Y\T) Z ∪ rect Y (Z\U) := by
    rintro v hv
    obtain ⟨⟨y,z⟩,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hy,hz⟩ := mem_product.mp hp
    by_cases ht : y∈T
    · by_cases hu : z∈U
      · obtain ⟨i,hi,eyi⟩ := mem_image.mp (ys ht)
        obtain ⟨j,hj,ezj⟩ := mem_image.mp (zs hu)
        apply mem_union_left
        apply mem_union_left
        refine mem_image.mpr ⟨i+j,mem_range.mpr (Nat.add_lt_add (mem_range.mp hi) (mem_range.mp hj)),?_⟩
        change a+b+(i+j)•(1:ZMod N)=y+z
        change a+i•(1:ZMod N)=y at eyi
        change b+j•(1:ZMod N)=z at ezj
        rw [add_nsmul]
        abel_nf at *
        linear_combination eyi+ezj
      · exact mem_union_right _ (mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,mem_sdiff.mpr ⟨hz,hu⟩⟩,rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(y,z),mem_product.mpr ⟨mem_sdiff.mpr ⟨hy,ht⟩,hz⟩,rfl⟩))
  have ic : I.card ≤ L+J := card_image_le.trans_eq (card_range _)
  have bd (X V : Finset (ZMod N)) : (rect X V).card ≤ X.card*V.card := card_image_le.trans_eq (card_product ..)
  have ly := bd (Y\T) Z
  have lz := bd Y (Z\U)
  rw [card_sdiff_of_subset yt] at ly
  rw [card_sdiff_of_subset zu] at lz
  have d := (card_le_card sub).trans (card_union_le ..)
  have e := card_union_le I (rect (Y\T) Z)
  omega

theorem separated_triangle {X Y Z : Finset (ZMod N)} {L J K : ℕ}
    (xy : nearCell X Y L) (xz : nearCell X Z J)
    (smallY : 4*X.card ≤ Y.card) (smallZ : 4*X.card ≤ Z.card) : ¬nearCell Y Z K := by
  rintro ⟨len,_,c,cap,hits⟩
  obtain ⟨a,T,yt,ys,ym,l⟩ := concentrated_row xy
  obtain ⟨b,U,zu,zs,zm,j⟩ := concentrated_row xz
  have sum := short_sum_bound Y Z T U yt zu ys zs
  have limited : (rect Y Z ∩ cell c 1 K).card ≤ (rect Y Z).card := card_le_card inter_subset_left
  have dy := Nat.sub_add_cancel (card_le_card yt)
  have dz := Nat.sub_add_cancel (card_le_card zu)
  have yr : 100*(Y.card-T.card) ≤ Y.card := by omega
  have zr : 100*(Z.card-U.card) ≤ Z.card := by omega
  nlinarith only [cap,hits,len,sum,limited,l,j,Nat.mul_le_mul_right Z.card yr,
    Nat.mul_le_mul_left Y.card zr,Nat.mul_le_mul_right Y.card smallZ,Nat.mul_le_mul_right Z.card smallY]

#print axioms separated_triangle
end Green33GeometricCells
