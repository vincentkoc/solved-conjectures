import Green53ParityThresholds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Independent binary columns modulo a subspace -/

open scoped Pointwise

open Finset Submodule Module
open Green53ParityThreshold
open scoped Pointwise BigOperators
namespace Green51BoundaryRank

abbrev Word (n : ℕ) := Fin n → F

def weight {n : ℕ} (x : Word n) : ℕ := (univ.filter (fun i => x i ≠ 0)).card

theorem binary_step {n : ℕ} (U : Submodule F (Word n)) (a y : Word n)
    (h : y∈U⊔F ∙ a) : y∈U ∨ y+a∈U := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rcases (show ∀ c : F,c=0 ∨ c=1 by decide) c with rfl|rfl
  · exact Or.inl (by simpa using hu)
  · exact Or.inr (by simpa only [one_smul,add_assoc,ZModModule.add_self,add_zero] using hu)

theorem rank_step {n : ℕ} (U : Submodule F (Word n)) {a : Word n} (fresh : a∉U) :
    Module.finrank F ↥(U⊔F ∙ a)=Module.finrank F U+1 := by
  have nz : a≠0 := fun ea => fresh (ea ▸ U.zero_mem)
  have dis : Disjoint U (F ∙ a) := (Submodule.disjoint_span_singleton' nz).mpr fresh
  have rank := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ a)
  have meet : U⊓(F ∙ a)=⊥ := disjoint_iff.mp dis
  rw [meet] at rank
  simpa [finrank_span_singleton nz] using rank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem column_basis (U : Submodule F (Word n)) (a : V → Word n) (T : Finset V) :
    ∃ (I : Finset V) (S : Submodule F (Word n)), I⊆T ∧ U≤ S ∧ (∀ i∈T,a i∈S) ∧
      Module.finrank F S=Module.finrank F U+I.card ∧
      ∀ z∈S, ∃ J⊆I,z+(∑ j∈J,a j)∈U := by
  classical
  induction T using Finset.induction with
  | empty =>
    refine ⟨∅,U,Subset.rfl,le_rfl,by simp,by simp,?_⟩
    intro z hz
    exact ⟨∅,Subset.rfl,by simpa using hz⟩
  | insert x T hx ih =>
    obtain ⟨I,S,it,us,cols,dim,rep⟩ := ih
    by_cases inside : a x∈S
    · refine ⟨I,S,it.trans (subset_insert _ _),us,?_,dim,rep⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hm
      · exact inside
      · exact cols j hm
    · let S' := S⊔F ∙ a x
      have ss : S≤ S' := le_sup_left
      have ax : a x∈S' := (show F ∙ a x≤ S' from le_sup_right) (Submodule.mem_span_singleton_self _)
      have xi : x∉I := fun h => hx (it h)
      refine ⟨insert x I,S',insert_subset_insert _ it,us.trans ss,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hm
        · exact ax
        · exact ss (cols j hm)
      · rw [card_insert_of_notMem xi,←Nat.add_assoc,←dim]
        exact rank_step S inside
      · intro z hz
        rcases binary_step S (a x) z hz with h|h
        · obtain ⟨J,ji,jz⟩ := rep z h
          exact ⟨J,ji.trans (subset_insert _ _),jz⟩
        · obtain ⟨J,ji,jz⟩ := rep (z+a x) h
          have xj : x∉J := fun h => xi (ji h)
          exact ⟨insert x J,insert_subset_insert _ ji,by simpa only [sum_insert xj,←add_assoc] using jz⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.binary_step
#print axioms Green51BoundaryRank.rank_step
#print axioms Green51BoundaryRank.column_basis
