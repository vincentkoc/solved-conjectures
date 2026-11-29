import Erdos722CyclicMatchProbability
import Mathlib.Data.Fintype.CardEmbedding

/-! For a prescribed matching, the labels on the path heads are distinct.
Counting their injections gives a falling factorial even for short free orders. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem matching_injection_bound (A B : Finset X) (f : X → X) (onto : A.image f=B)
    (τ : Perm X) (long : LongCycles τ (A∩B).card) (V : Finset (Perm X))
    (intertwines : ∀ g∈V,∀ x∈A,g (f x)=τ (g x)) :
    V.card≤(Fintype.card X).descFactorial (A\B).card*(Fintype.card X-(A∪B).card).factorial := by
  classical
  let key (g : Perm X) : ↥(A\B) ↪ X := ⟨fun x => g x,g.injective.comp Subtype.val_injective⟩
  have cover : ∀ g∈V,key g∈(univ : Finset (↥(A\B) ↪ X)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise cover]
  apply (sum_le_sum ?_).trans_eq
    (show (∑ _v : ↥(A\B) ↪ X,(Fintype.card X-(A∪B).card).factorial)=_ by
      simp only [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_coe]
      rfl)
  intro v _
  apply completion_bound
  intro g hg h hh
  obtain ⟨gm,gk⟩ := mem_filter.mp hg
  obtain ⟨hm,hk⟩ := mem_filter.mp hh
  apply determined_on_union A B f onto τ long _ _ (intertwines _ gm) (intertwines _ hm)
  intro x hx
  exact congrArg (fun u : ↥(A\B) ↪ X => u ⟨x,hx⟩) (gk.trans hk.symm)

theorem translate_injection_bound (A B : Finset X) (τ : Perm X) (long : LongCycles τ (A∩B).card)
    (size : A.card=B.card) :
    (labelHits A B τ).card≤A.card.factorial*(Fintype.card X).descFactorial (A\B).card*
      (Fintype.card X-(A∪B).card).factorial := by
  classical
  let V (e : ↥A ≃ ↥B) := (univ : Finset (Perm X)).filter
    fun g => ∀ x : A,g (e x)=τ (g x)
  have cover : labelHits A B τ⊆univ.biUnion V := by
    intro g hg
    have hit := (mem_filter.mp hg).2
    let ρ := (g.trans τ).trans g.symm
    have sends (x : X) : x∈A ↔ ρ x∈B := by
      have m := congrArg (fun C : Finset X => τ (g x)∈C) hit
      simpa only [mem_map_equiv,symm_apply_apply,ρ,trans_apply] using Iff.of_eq m
    exact mem_biUnion.mpr ⟨ρ.subtypeEquiv sends,mem_univ _,mem_filter.mpr ⟨mem_univ _,by
      intro x
      change g (g.symm (τ (g x)))=_
      simp⟩⟩
  have bound (e : ↥A ≃ ↥B) : (V e).card≤(Fintype.card X).descFactorial (A\B).card*
      (Fintype.card X-(A∪B).card).factorial := by
    let f (x : X) := if hx : x∈A then (e ⟨x,hx⟩).val else x
    have onto : A.image f=B := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        simpa only [f,dif_pos hy] using (e ⟨y,hy⟩).property
      · intro hx
        let y := e.symm ⟨x,hx⟩
        exact mem_image.mpr ⟨y,y.property,by simp [f,y]⟩
    apply matching_injection_bound A B f onto τ long
    intro g hg x hx
    simpa only [f,dif_pos hx] using (mem_filter.mp hg).2 ⟨x,hx⟩
  have eqv : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun e _ => bound e)).trans_eq (by simp [Fintype.card_equiv eqv,Nat.mul_assoc]))

#print axioms matching_injection_bound
#print axioms translate_injection_bound
end
end Erdos722.CyclicPacking
