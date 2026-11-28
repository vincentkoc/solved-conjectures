import Green51FlatSections
import Green51ShortenedRelations

/-! # A relation certificate for a flat on a subset of the sites -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TenDimensions
open Green51ShortenedRelations
open Green51PairedTypes (directions)
open scoped Classical Pointwise
namespace Green51NineteenCompletions
local notation "F" => ZMod 2
local notation "V" => Cube 12

theorem relation_of_subset_flat {n : ℕ} (a : Fin n → V) (inj : Function.Injective a)
    (A : Finset V) (sub : A⊆univ.image a) (large : 5≤A.card)
    (free : ¬FlatAt (univ.image a) 0) (flat : ∃ p,FlatAt A p) :
    ∃ z : (augmented a).ker, (supp z.val).card=16 ∧ (supp z.val).image a ⊆ A ∧
      16≤contained (augmented a).ker (supp z.val) := by
  classical
  have short : ¬∃ T⊆A,(T.card=4 ∨ T.card=6) ∧ (∑ x∈T,x)=0 := by
    intro h
    exact free (Green51FlatSections.flat_mono sub
      ((flat_zero A).mpr ((Green51SparseDimensions.linear_three_iff A large).mpr h)))
  obtain ⟨T,inside,size,zero,rank⟩ := ((Green51AffineRankTest.affine_iff A large).mp flat).resolve_left short
  let u := univ.filter (fun i => a i∈T)
  have im : u.image a=T := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (sub (inside hx))
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have card : u.card=16 :=
    (card_image_of_injective _ inj).symm.trans ((congrArg Finset.card im).trans size)
  let z : Cube n := fun i => if i∈u then 1 else 0
  have mask : supp z=u := by ext i; by_cases h:i∈u <;> simp [supp,z,h]
  have ker : augmented a z=0 := by
    rw [Green51ShortenedRelations.support_sum,mask]
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,card]; decide
    · simp only [Prod.snd_sum,Prod.snd_zero]
      rwa [←im,sum_image inj.injOn] at zero
  refine ⟨⟨z,ker⟩,mask ▸ card,?_,?_⟩
  · change (supp z).image a⊆A
    rwa [mask,im]
  · change 16≤contained (augmented a).ker (supp z)
    rw [mask,contained_count a u (card_pos.mp (by omega)),card,im]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 4≤16-1-Module.finrank F (directions T) by omega)

end Green51NineteenCompletions
#print axioms Green51NineteenCompletions.relation_of_subset_flat