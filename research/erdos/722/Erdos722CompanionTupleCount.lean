import Mathlib.Tactic
import Mathlib.Data.Fintype.Powerset

/-! Count distinct tuples when all requested traces on one support are realizable. -/
namespace Erdos722.MultiwayIntersections
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def companionTuples (q : ℕ) (F : Finset (Finset X)) (H P : Finset X) : Finset (Fin q → F) :=
  univ.filter fun g => Function.Injective g ∧
    (∀ i,(g i).val≠H ∧ H∩(g i).val⊆P) ∧
    ∀ i j,i≠j → (g i).val∩(g j).val⊆H

theorem count_companions {q : ℕ} {F : Finset (Finset X)} {H P : Finset X} (ph : P⊆H)
    (can : ∀ S : Fin q → Finset X, (∀ i,S i⊆P) →
      ∃ G : Fin q → Finset X, (∀ i,G i∈F ∧ G i≠H) ∧ Function.Injective G ∧
        (∀ i,H∩G i=S i) ∧ ∀ i j,i≠j → G i∩G j=S i∩S j) :
    2^(q*P.card) ≤ (companionTuples q F H P).card := by
  choose G hG using fun s : Fin q → P.powerset => can (fun i => (s i).val) (fun i => mem_powerset.mp (s i).prop)
  let f (s : Fin q → P.powerset) (i : Fin q) : F := ⟨G s i,((hG s).1 i).1⟩
  have inj : Function.Injective f := by
    intro s t eq
    funext i
    apply Subtype.ext
    have gi : G s i=G t i := congrArg Subtype.val (congrFun eq i)
    rw [←(hG s).2.2.1 i,←(hG t).2.2.1 i,gi]
  have sub : (univ.image f)⊆companionTuples q F H P := by
    intro g mem
    obtain ⟨s,_,rfl⟩ := mem_image.mp mem
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro i j eq
      exact (hG s).2.1 (congrArg Subtype.val eq)
    · intro i
      refine ⟨((hG s).1 i).2,?_⟩
      change H∩G s i⊆P
      rw [(hG s).2.2.1 i]
      exact mem_powerset.mp (s i).prop
    · intro i j ne
      change G s i ∩ G s j⊆H
      rw [(hG s).2.2.2 i j ne]
      exact (inter_subset_left.trans (mem_powerset.mp (s i).prop)).trans ph
  have size := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_powerset,←pow_mul,Nat.mul_comm] at size
  exact size

#print axioms count_companions
end
end Erdos722.MultiwayIntersections
