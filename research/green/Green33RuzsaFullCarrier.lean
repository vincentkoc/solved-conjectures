import Green33RuzsaCyclicCarrier

/-! The full reflected carrier has density-one coverage and normalized size two.
The finite estimate also allows arbitrary deletion and addition of labels. -/
namespace Green33RuzsaRows
open Finset
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime]
local notation "F" => ZMod p

private theorem carrier_size (w : Fˣ) (v : F) :
    (carrier w v).card≤2*(p-1) ∧ 2*(p-1)≤(carrier w v).card+2 := by
  have eq : (reflected w v).card=p-1 := by
    rw [reflected,card_image_of_injective _ (fun x y h => point_inj (sub_right_inj.mp h)),card_univ,ZMod.card_units]
  have h := card_union_add_card_inter (base F) (reflected w v)
  have small := overlap w v
  rw [←carrier,base_card,eq] at h
  omega

private theorem almost_full (w : Fˣ) (v : F) :
    (univ\(carrier w v+carrier w v)).card≤2*(p-1) := by
  let S := (univ : Finset Fˣ).offDiag
  let f (r : Fˣ×Fˣ) := mixed w v r.1 r.2
  have sub : S.image f⊆carrier w v+carrier w v := by
    intro z hz
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
    have eq : f (x,y)=point x+(center w v-point y) := by unfold f mixed;abel
    rw [eq]
    exact add_mem_add (mem_union_left _ (mem_image_of_mem point (mem_univ x)))
      (mem_union_right _ (mem_image_of_mem _ (mem_univ y)))
  have inj : Set.InjOn f S := by
    rintro ⟨x,y⟩ hx ⟨r,s⟩ _ eq
    obtain ⟨rfl,rfl⟩ := mixed_unique (mem_offDiag.mp hx).2.2 eq
    rfl
  have lower := card_le_card sub
  rw [card_image_of_injOn inj,show S=(univ : Finset Fˣ).offDiag from rfl,offDiag_card,card_univ,ZMod.card_units] at lower
  have total : Fintype.card (Space F)=(p-1)*p := by
    rw [Fintype.card_prod,ZMod.card]
    rw [Fintype.card_congr (Additive.toMul : Additive Fˣ ≃ Fˣ),ZMod.card_units]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,total]
  have pp := hp.out.two_le
  have id : (p-1)*p=(p-1)*(p-1)+(p-1) := by
    conv_lhs => rhs;rw [show p=p-1+1 by omega]
    ring
  omega

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem carrierAt_size (e : G ≃+ Space F) (b t : G) :
    (carrierAt e b t).card≤2*(p-1) ∧ 2*(p-1)≤(carrierAt e b t).card+2 := by
  simpa only [carrierAt,card_map] using carrier_size (e t).1.toMul (e t).2

/-- All but at most 2(p−1) residues are present in the full self-sumset.
Each removed label can cost at most a further 2(p−1) sums. -/
theorem carrier_deletion_upper (e : G ≃+ Space F) (b t : G) (A : Finset G) :
    (univ\(A+A)).card≤2*(p-1)*(1+(carrierAt e b t\A).card) := by
  let C := carrierAt e b t
  have fit : univ\(A+A)⊆(univ\(C+C))∪((C\A)+C) := by
    intro z hz
    by_cases zc : z∈C+C
    · apply mem_union_right
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp zc
      by_cases xa : x∈A
      · have ya : y∉A := fun h => (mem_sdiff.mp hz).2 (add_mem_add xa h)
        rw [add_comm x y]
        exact add_mem_add (mem_sdiff.mpr ⟨hy,ya⟩) hx
      · exact add_mem_add (mem_sdiff.mpr ⟨hx,xa⟩) hy
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,zc⟩)
  have h := (card_le_card fit).trans (card_union_le ..)
  have one : (univ\(C+C)).card≤2*(p-1) := (carrierAt_holes e b t).trans_le (almost_full ..)
  have two : ((C\A)+C).card≤(C\A).card*(2*(p-1)) :=
    card_add_le.trans (Nat.mul_le_mul_left _ (carrierAt_size e b t).1)
  change _≤2*(p-1)*(1+(C\A).card)
  nlinarith only [h,one,two]

#print axioms carrierAt_size
#print axioms carrier_deletion_upper
end Green33RuzsaRows
