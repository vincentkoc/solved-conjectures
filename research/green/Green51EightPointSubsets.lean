import Green51TwentyLabelCount

/-! # Eight-point zero sums are invariant under affine equivalence -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection Green51TwentyOrbitClassification Green51TwentyLabelCount
open scoped Classical Pointwise
namespace Green51NineteenCompletions
local notation "V" => Cube 12

def octads (A : Finset V) := (A.powersetCard 8).filter (fun T => ∑ x∈T,x = 0)

private theorem octads_le {A B : Finset V} (h : SameOrbit A B) :
    (octads A).card ≤ (octads B).card := by
  obtain ⟨g,t,rfl⟩ := h
  let f (x:V) := g x+t
  have inj : Function.Injective f := fun _ _ h => g.injective (add_right_cancel h)
  apply card_le_card_of_injOn (image f) _ (image_injective inj).injOn
  intro T hT
  obtain ⟨mem,zero⟩ := mem_filter.mp hT
  obtain ⟨sub,size⟩ := mem_powersetCard.mp mem
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image sub,
    (card_image_of_injective _ inj).trans size⟩,?_⟩
  rw [sum_image (fun _ _ _ _ eq => inj eq)]
  change ∑ x∈T,(g x+t)=0
  rw [sum_add_distrib,←map_sum,zero,map_zero,zero_add,sum_const,size,show 8=4*2 by decide,
    mul_nsmul,two_nsmul,ZModModule.add_self]

theorem octads_eq {A B : Finset V} (h : SameOrbit A B) :
    (octads A).card=(octads B).card := Nat.le_antisymm (octads_le h) (octads_le (reverse_orbit h))

/-- Count physical octads using the relation words supported on a specified set of sites. -/
theorem count {n : ℕ} {I : Type*} [Fintype I] (a : Fin n → V) (inj : Function.Injective a)
    (e : I ≃ (augmented a).ker) (s : Finset (Fin n)) :
    (octads (s.image a)).card =
      (univ.filter (fun j : I => (supp (e j).val).card=8 ∧ supp (e j).val⊆s)).card := by
  classical
  symm
  apply card_bij (fun j _ => (supp (e j).val).image a)
  · intro j hj
    obtain ⟨sz,sub⟩ := (mem_filter.mp hj).2
    have z : augmented a (e j).val=0 := (e j).property
    rw [Green51ShortenedRelations.support_sum] at z
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨image_subset_image sub,
      (card_image_of_injective _ inj).trans sz⟩,?_⟩
    rw [sum_image inj.injOn]
    simpa only [Prod.snd_sum,Prod.snd_zero] using congrArg Prod.snd z
  · intro i hi j hj eq
    have se := image_injective inj eq
    apply e.injective
    apply Subtype.ext
    funext v
    have h : v∈supp (e i).val ↔ v∈supp (e j).val := by rw [se]
    simp only [supp,mem_filter,mem_univ,true_and] at h
    rcases (show ∀ u : ZMod 2,u=0 ∨ u=1 from by decide) ((e i).val v) with a|a <;>
      rcases (show ∀ u : ZMod 2,u=0 ∨ u=1 from by decide) ((e j).val v) with b|b <;> simp_all
  · intro T hT
    obtain ⟨m,zero⟩ := mem_filter.mp hT
    obtain ⟨sub,size⟩ := mem_powersetCard.mp m
    let U := s.filter (fun i => a i∈T)
    have image : U.image a=T := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hx)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    let z : Cube n := fun i => if i∈U then 1 else 0
    have sup : supp z=U := by ext i; by_cases h:i∈U <;> simp [z,supp,h]
    have card : U.card=8 := (card_image_of_injective _ inj).symm.trans ((congrArg Finset.card image).trans size)
    have ker : augmented a z=0 := by
      rw [Green51ShortenedRelations.support_sum,sup]
      apply Prod.ext
      · simp only [Prod.fst_sum,Prod.fst_zero,sum_const,card]; decide
      · simp only [Prod.snd_sum,Prod.snd_zero]
        rwa [←image,sum_image inj.injOn] at zero
    let j := e.symm ⟨z,ker⟩
    have ea : (e j).val=z := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [ea,sup]; exact ⟨card,filter_subset ..⟩
    · rwa [ea,sup]

end Green51NineteenCompletions
#print axioms Green51NineteenCompletions.octads_eq
#print axioms Green51NineteenCompletions.count