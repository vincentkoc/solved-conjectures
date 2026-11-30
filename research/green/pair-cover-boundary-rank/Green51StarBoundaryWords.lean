import Green51OddBoundaryWords
import Mathlib.LinearAlgebra.Quotient.Defs

/-! # Cancelling a binary syndrome on the leaves of a star -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped symmDiff BigOperators
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

def Allows (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n)) (slack : ℕ) : Prop :=
  ∀ Y⊆T,∀ v∈U,∀ k,Reaches Q Y v k → Y.card≤ k+slack

abbrev Controls (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n)) := Allows Q T U 0

theorem star_word (Q : V → V → Word n) (c : V) (J : Finset V) (avoid : c∉J) :
    ∃ B : Finset V,J⊆B ∧ B⊆insert c J ∧ Reaches Q B (∑ j∈J,Q c j) J.card := by
  classical
  induction J using Finset.induction with
  | empty => exact ⟨∅,Subset.rfl,empty_subset _,by simpa using zero_word Q⟩
  | insert j J fresh ih =>
    have cne : c≠j := fun e => avoid (e ▸ mem_insert_self _ _)
    have cj : c∉J := fun h => avoid (mem_insert_of_mem h)
    obtain ⟨B,low,high,old⟩ := ih cj
    have jb : j∉B := fun h => (mem_insert.mp (high h)).elim (fun e => cne e.symm) fresh
    let B' := ({c,j}:Finset V) ∆ B
    refine ⟨B',?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|xj
      · simpa [B',mem_symmDiff,jb]
      · have xc : x≠c := fun e => cj (e ▸ xj)
        have xne : x≠j := fun e => fresh (e ▸ xj)
        simp [B',mem_symmDiff,xc,xne,low xj]
    · intro x hx
      rcases mem_symmDiff.mp hx with h|h
      · rcases mem_insert.mp h.1 with rfl|hj
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp hj)))
      · rcases mem_insert.mp (high h.1) with rfl|xj
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem xj)
    · simpa only [B',sum_insert fresh,card_insert_of_notMem fresh,add_comm 1 J.card] using
        (Reaches.edge (Q:=Q) c j cne).combine old

theorem allows_remove (Q : V → V → Word n) (T I : Finset V) (c : V)
    (U S : Submodule F (Word n)) {slack : ℕ} (ctrl : Allows Q T U slack) (ct : c∈T)
    (it : I⊆T.erase c) (rep : ∀ v∈S,∃ J⊆I,v+(∑ j∈J,Q c j)∈U) :
    Allows Q (T \ insert c I) S slack := by
  classical
  intro Y yt v hv k w
  obtain ⟨J,ji,zero⟩ := rep v hv
  have jt : J⊆T.erase c := ji.trans it
  obtain ⟨B,low,high,star⟩ := star_word Q c J (fun h => (mem_erase.mp (jt h)).1 rfl)
  have bi : B⊆insert c I := high.trans (insert_subset_insert _ ji)
  have bt : B⊆T := bi.trans (insert_subset ct (it.trans (erase_subset _ _)))
  have sep : Disjoint Y B := disjoint_left.mpr (fun _ hy hb => (mem_sdiff.mp (yt hy)).2 (bi hb))
  have both := union_word w star sep
  have cap := ctrl _ (union_subset (yt.trans sdiff_subset) bt) _ zero _ both
  rw [card_union_of_disjoint sep] at cap
  have sz := card_le_card low
  omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.star_word
#print axioms Green51BoundaryRank.allows_remove
