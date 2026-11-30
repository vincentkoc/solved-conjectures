import Green51SingletonRowCoupons

/-! # Exact exceptional counts for rare coordinates and surviving labels -/

open scoped Pointwise

open Finset Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats
open scoped Classical
variable {I A L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

noncomputable def many_sites (I : Type*) [Fintype I] (U : Finset A) (j : ℕ) : Finset (I→A) :=
  univ.filter fun f => j≤(univ.filter fun i => f i∈U).card

theorem many_site_count (U : Finset A) (j : ℕ) :
    (many_sites I U j).card*Fintype.card A^j ≤ (Fintype.card I*U.card)^j*Fintype.card A^Fintype.card I := by
  classical
  let T := (univ:Finset I)×ˢU
  let e := Equiv.refl (I×A)
  have sub : many_sites I U j⊆many_in e T j := by
    intro f hf
    apply many_in_mem
    let embed : I ↪ I×A := ⟨fun i => (i,f i),fun _ _ h => congrArg Prod.fst h⟩
    have inside : (univ.filter fun i => f i∈U).map embed⊆ T∩sample e f := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      exact mem_inter.mpr ⟨mem_product.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    exact (mem_filter.mp hf).2.trans (by simpa only [card_map] using card_le_card inside)
  have h := (Nat.mul_le_mul_right _ (card_le_card sub)).trans (many_in_count e T j)
  have lim := (Nat.choose_le_pow T.card j)
  simpa [T] using h.trans (Nat.mul_le_mul_right _ lim)

noncomputable def many_marks (I : Type*) [Fintype I] (g : A→Finset L) (T : Finset L) (t : ℕ) :=
  (T.powersetCard t).biUnion fun S => hits I (mark_label g) (S.image some)

theorem mark_mem {g : A→Finset L} {a : A} {z : L} (h : mark_label g a=some z) : z∈g a := by
  unfold mark_label at h
  split at h
  next h' => exact (Option.some.inj h) ▸ h'.choose_spec
  next => contradiction

theorem marks_count (g : A→Finset L) (T : Finset L) (t j : ℕ) (ap : 0<Fintype.card A)
    (four : Fintype.card I=j*4) (budget : ∀ z∈T,
      Fintype.card I*(univ.filter fun a => z∈g a).card≤2*Fintype.card A) :
    (many_marks I g T t).card*16^t ≤ T.card.choose t*15^t*Fintype.card A^Fintype.card I := by
  classical
  rw [←card_powersetCard t T,Nat.mul_assoc]
  apply scaled_union_le
  intro S hS
  obtain ⟨inT,size⟩ := mem_powersetCard.mp hS
  have sz : (S.image some).card=t := (card_image_of_injective _ (Option.some_injective L)).trans size
  have step := sparse_coupons (mark_label g) (S.image some) j four ap (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (budget z (inT hz))
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,mark_mem (mem_filter.mp ha).2⟩)
  simpa only [sz,Nat.mul_comm (16^t)] using step

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.many_sites
#print axioms Green51RectangularGraphFlats.many_site_count
#print axioms Green51RectangularGraphFlats.many_marks
#print axioms Green51RectangularGraphFlats.mark_mem
#print axioms Green51RectangularGraphFlats.marks_count
