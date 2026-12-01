import Green51DistinctRelationPivots

/-! # counting one determined component at a specified coordinate -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51EvenRelationCovers

variable {J A B V : Type*} [Fintype J] [Fintype A] [Fintype B] [AddCommGroup V]

theorem partial_extension (S : Finset J) (i : J) (hi : i ∈ S) (v : A → V) (b : A → B)
    (joint : Function.Injective (fun x => (v x,b x))) (s : V) :
    Nat.card {x : J → A // (∑ a ∈ S,v (x a)) = s} ≤
      Fintype.card B * Fintype.card A^(Fintype.card J-1) := by
  classical
  let f : {x : J → A // (∑ a ∈ S,v (x a)) = s} → B × ({j : J // j ≠ i} → A) :=
    fun x => (b (x.val i), fun j => x.val j.val)
  have inj : Function.Injective f := by
    intro x y eq
    have outside (a : J) (na : a ≠ i) : x.val a = y.val a :=
      congrFun (congrArg Prod.snd eq) ⟨a,na⟩
    have vi : v (x.val i) = v (y.val i) := by
      apply recover_pivot S hi id Function.injective_id (x.property.trans y.property.symm)
      intro a _ na
      exact congrArg v (outside a na)
    have bi : b (x.val i) = b (y.val i) := congrArg Prod.fst eq
    apply Subtype.ext
    funext a
    by_cases hit : a = i
    · subst a
      exact joint (Prod.ext vi bi)
    · exact outside a hit
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_subtype_compl] using Fintype.card_le_of_injective f inj

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.partial_extension
