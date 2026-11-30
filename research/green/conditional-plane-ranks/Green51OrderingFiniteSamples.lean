import Green51VacantPlaneFamily
import Mathlib.Data.Fintype.Perm

/-! # Equal ordering counts for samples of a fixed size -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset
open scoped Classical

noncomputable def support {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) :=
  univ.image v

private noncomputable def orderEquiv {α : Type*} [DecidableEq α] (S : Finset α)
    {k : ℕ} (size : S.card=k) : {v : Fin k → α // support v=S} ≃ (Fin k ≃ S) where
  toFun v := by
    let f (i : Fin k) : S := ⟨v.1 i, (congrArg (fun T : Finset α => v.1 i ∈ T) v.2).mp (mem_image_of_mem _ (mem_univ i))⟩
    apply Equiv.ofBijective f
    apply (Fintype.bijective_iff_surjective_and_card _).2
    refine ⟨?_,by simp [size]⟩
    intro y
    have h : y.1∈support v.1 := v.2.symm ▸ y.2
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ⟨i,Subtype.ext hi⟩
  invFun e := ⟨fun i => (e i).1,by
    ext y
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (e i).2
    · intro h
      obtain ⟨i,hi⟩ := e.surjective ⟨y,h⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

theorem support_fibre_card {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    {k : ℕ} (size : S.card=k) :
    (univ.filter (fun v : Fin k → α => support v=S)).card=k.factorial := by
  have eq := Fintype.card_congr (orderEquiv S size)
  have e : Fin k ≃ S := Fintype.equivOfCardEq (by simp [size])
  rw [Fintype.card_equiv e,Fintype.card_fin] at eq
  simpa [Fintype.card_subtype] using eq

theorem count_orderings {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Finset α))
    {k : ℕ} (size : ∀ S∈C,S.card=k) :
    (univ.filter (fun v : Fin k → α => support v∈C)).card=C.card*k.factorial := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_const_nat (fun S h => support_fibre_card S (size S h))

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.support_fibre_card
#print axioms Green51ConditionalPlaneRanks.count_orderings
