import Mathlib

/-! # counting restrictions by coordinates determined by a zero-sum equation -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51EvenRelationCovers

variable {J A : Type*} [Fintype J] [Fintype A]

theorem erase_bound (S : Finset J) (P : (J → A) → Prop)
    (unique : ∀ x y, P x → P y → (∀ i ∉ S,x i = y i) → x = y) :
    (univ.filter P).card ≤ Fintype.card A^(Fintype.card J-S.card) := by
  classical
  let erase : {x // P x} → ({i : J // i ∉ S} → A) := fun x i => x.val i.val
  have inj : Function.Injective erase := by
    intro x y eq
    apply Subtype.ext
    exact unique x.val y.val x.property y.property (fun i hi => congrFun eq ⟨i,hi⟩)
  have bound := Fintype.card_le_of_injective erase inj
  simpa only [Fintype.card_subtype P,Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_coe] using bound

theorem single_extension (S : Finset J) (i : J) (hi : i ∈ S) {V : Type*} [AddCommGroup V]
    (v : A → V) (inj : Function.Injective v) (target : V) :
    (univ.filter (fun x : J → A => ∑ a ∈ S,v (x a) = target)).card ≤ Fintype.card A^(Fintype.card J-1) := by
  classical
  simpa using erase_bound ({i} : Finset J) (fun x : J → A => ∑ a ∈ S,v (x a) = target) (by
    intro x y hx hy eq
    funext j
    by_cases same : j = i
    · subst j
      apply inj
      have rest : ∑ a ∈ S.erase i,v (x a) = ∑ a ∈ S.erase i,v (y a) := by
        apply sum_congr rfl
        intro a ha
        rw [eq a (by simpa using (mem_erase.mp ha).1)]
      have full := hx.trans hy.symm
      rw [← add_sum_erase S (fun a => v (x a)) hi,
          ← add_sum_erase S (fun a => v (y a)) hi,rest] at full
      exact add_right_cancel full
    · exact eq j (by simpa using same))

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.erase_bound
#print axioms Green51EvenRelationCovers.single_extension
