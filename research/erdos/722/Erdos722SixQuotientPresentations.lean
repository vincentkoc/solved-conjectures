import Erdos722OrderedQuotientFrames

/-! # Six presentations of a binary plane quotient up to an invertible output change -/
namespace Erdos722.IndexFourMotions
open Equiv Finset FourPoint MaximalMotions IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def moveHom (s : Colour) : Fibre →+ Fibre where
  toFun := move s
  map_zero' := move_zero s
  map_add' := move_add s

theorem move_injective (s : Colour) : Function.Injective (moveHom s) :=
  Function.LeftInverse.injective (move_inv s)

theorem move_surjective (s : Colour) : Function.Surjective (moveHom s) := by
  intro y
  exact ⟨move s⁻¹ y,by change move s _=y;simpa only [inv_inv] using move_inv s⁻¹ y⟩

theorem distinct_moves {s t : Colour} (eq : ∀ v,moveHom s v=moveHom t v) : s=t := by
  apply Equiv.ext
  intro i
  have h := eq (vector i)
  change move s (vector i)=move t (vector i) at h
  rw [move_vector,move_vector] at h
  simpa only [direction_vector] using congrArg direction h

theorem twist_cut (s : Colour) (g : Gauge d) (L : Datum d →+ Fibre) :
    jointCut g ((moveHom s).comp L)=jointCut g L := by
  ext p
  constructor
  · rintro ⟨v,z,rfl⟩
    exact ⟨v,(move_injective s) (z.trans (moveHom s).map_zero.symm),rfl⟩
  · rintro ⟨v,z,rfl⟩
    exact ⟨v,by rw [AddMonoidHom.comp_apply,z,map_zero],rfl⟩

theorem six_presentations {I : Type*} [DecidableEq I] (S : Finset I) (P : I → (Datum d →+ Fibre))
    (inject : Function.Injective P) (onto : ∀ i∈S,Function.Surjective (P i))
    (closed : ∀ i∈S,∀ s : Colour,∃ j∈S,P j=(moveHom s).comp (P i))
    (g : Gauge d) {K : Subgroup (Perm (Fin (4*2^d)))} (hk : K∈S.image (fun i => jointCut g (P i))) :
    (S.filter fun i => jointCut g (P i)=K).card=6 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
  let F := P r
  let C := S.filter fun i => jointCut g (P i)=jointCut g F
  have sur := onto r hr
  obtain ⟨a,one⟩ := sur (1,0)
  obtain ⟨b,two⟩ := sur (0,1)
  let obs (i : I) := (P i a,P i b)
  have same {i : I} (hi : i∈C) (x : Datum d) : F x=0 ↔ P i x=0 :=
    equal_kernel g (mem_filter.mp hi).2.symm x
  have small : C.image obs ⊆ independentOutputs := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact comparison_outputs F (P i) (same hi) one two
  have inj : Set.InjOn obs C := fun _ hi _ hj eq => inject
    (pair_determines F _ _ (same hi) (same hj) one two (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  apply le_antisymm ((card_image_of_injOn inj).symm.le.trans ((card_le_card small).trans_eq six_outputs))
  choose lift mem val using closed r hr
  have lift_inj : Function.Injective lift := by
    intro s t eq
    apply distinct_moves
    intro v
    obtain ⟨x,rfl⟩ := sur v
    exact DFunLike.congr_fun ((val s).symm.trans ((congrArg P eq).trans (val t))) x
  have large : (univ.image lift)⊆C := by
    intro j h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem s,by rw [val,twist_cut]⟩
  have bound := card_le_card large
  rw [card_image_of_injective _ lift_inj,card_univ] at bound
  exact (show Fintype.card Colour=6 by simp [Colour,Direction];decide) ▸ bound

#print axioms twist_cut
#print axioms six_presentations
end
end Erdos722.IndexFourMotions
