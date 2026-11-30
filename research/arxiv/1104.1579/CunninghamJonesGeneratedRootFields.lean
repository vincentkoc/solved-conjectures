import CunninghamJonesPointTransport
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-! A doubly transitive Galois action determines one-root subfields and ordered-pair degrees. -/
namespace CunninghamChain.JonesRootAction
open Polynomial Polynomial.Gal MulAction IntermediateField
noncomputable section

private theorem fixes_adjoin {F E : Type*} [Field F] [Field E] [Algebra F E]
    (S : Set E) (g : E ≃ₐ[F] E) :
    g∈(IntermediateField.adjoin F S).fixingSubgroup ↔ ∀ x∈S, g x=x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    exact h x (subset_adjoin F S hx)
  · intro h x hx
    apply IntermediateField.adjoin_induction F (p:=fun z _ => g z=z) h g.commutes _ _ _ hx
    · intro a b _ _ u v
      rw [map_add,u,v]
    · intro a _ u
      rw [map_inv₀,u]
    · intro a b _ _ u v
      rw [map_mul,u,v]

variable {F : Type*} [Field F] (f : F[X]) [IsGalois F f.SplittingField]
abbrev RootSpace := f.rootSet f.SplittingField

theorem single_root_atom [Nontrivial (RootSpace f)] (x : RootSpace f)
    (doub : IsMultiplyPretransitive f.Gal (RootSpace f) 2) :
    IsAtom (IntermediateField.adjoin F {x.val}) := by
  let : IsMultiplyPretransitive f.Gal (RootSpace f) 2 := doub
  let : IsPretransitive f.Gal (RootSpace f) := isPretransitive_of_is_two_pretransitive
  have co : IsCoatom (stabilizer f.Gal x) :=
    (isCoatom_stabilizer_iff_preprimitive f.Gal x).mpr (isPreprimitive_of_is_two_pretransitive doub)
  have eq : (IntermediateField.adjoin F {x.val}).fixingSubgroup=stabilizer f.Gal x := by
    ext g
    rw [fixes_adjoin]
    change (∀ z∈({x.val}:Set f.SplittingField), g z=z) ↔ (g : f.Gal) • x=x
    simp only [Set.mem_singleton_iff,forall_eq]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  apply (OrderIso.isAtom_iff IsGalois.intermediateFieldEquivSubgroup _).mp
  change IsCoatom (IntermediateField.adjoin F {x.val}).fixingSubgroup
  rwa [eq]

theorem pair_field_degree (xs : Fin 2 ↪ RootSpace f) (doub : IsMultiplyPretransitive f.Gal (RootSpace f) 2) :
    Module.finrank F (IntermediateField.adjoin F (Set.range (fun i => (xs i).val)))=
      (Fintype.card (RootSpace f))*((Fintype.card (RootSpace f))-1) := by
  classical
  let : IsPretransitive f.Gal (Fin 2 ↪ RootSpace f) := doub
  have eq : (IntermediateField.adjoin F (Set.range (fun i => (xs i).val))).fixingSubgroup=stabilizer f.Gal xs := by
    ext g
    rw [fixes_adjoin]
    change (∀ z∈Set.range (fun i => (xs i).val),g z=z) ↔ (g : f.Gal) • xs=xs
    constructor
    · intro h
      apply Function.Embedding.ext
      intro i
      exact Subtype.ext (h _ ⟨i,rfl⟩)
    · rintro e _ ⟨i,rfl⟩
      exact congrArg Subtype.val (congrArg (fun z : Fin 2 ↪ RootSpace f => z i) e)
  rw [finrank_eq_fixingSubgroup_index,eq]
  change (stabilizer f.Gal xs).index=_
  rw [index_stabilizer_of_transitive,Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq,Fintype.card_fin]
  simp [Nat.descFactorial_succ,Nat.mul_comm]

#print axioms single_root_atom
#print axioms pair_field_degree
end
end CunninghamChain.JonesRootAction
