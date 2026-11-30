import Green39NearbyKeySubsets
import Green39SpacingEdgeCoordinates

/-! # Counting cyclic key sets with two nearby members -/

open Finset Green39SpacingEdgeCoordinates
open scoped Classical

namespace Green39GapKeyNeighborhoods

variable {I : Type*} [Fintype I] [DecidableEq I]

def allowance (k j : ℕ) := if 2 ≤ j then 2*k*(k-2).choose (j-2) else 0

theorem bad_card (σ : I ≃ I) (one : ∀ i, i ≠ σ i) (two : ∀ i, i ≠ σ (σ i)) (j : ℕ) :
    (((univ : Finset I).powersetCard j).filter (fun S => ¬distant σ S)).card ≤
      allowance (Fintype.card I) j := by
  classical
  let target : I × Bool → I := fun e => if e.2 then σ (σ e.1) else σ e.1
  have ne (e : I × Bool) : e.1 ≠ target e := by
    rcases e with ⟨i,b⟩
    cases b <;> simp [target,one,two]
  have iff_bad (S : Finset I) : ¬distant σ S ↔ ∃ e∈(univ : Finset (I × Bool)), e.1∈S ∧ target e∈S := by
    simp only [mem_univ,true_and]
    constructor
    · intro bad
      by_contra no
      apply bad
      exact ⟨fun i hi h => no ⟨(i,false),hi,h⟩,fun i hi h => no ⟨(i,true),hi,h⟩⟩
    · rintro ⟨⟨i,b⟩,hi,h⟩ apart
      cases b
      · exact apart.1 i hi h
      · exact apart.2 i hi h
  by_cases enough : 2 ≤ j
  · have eqn := Green39NearbyKeySubsets.count (univ : Finset (I × Bool)) Prod.fst target (fun e _ => ne e) j
    simpa [iff_bad,allowance,enough,Nat.mul_comm] using eqn
  · have empty : (((univ : Finset I).powersetCard j).filter (fun S => ¬distant σ S))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S h
      obtain ⟨hS,bad⟩ := mem_filter.mp h
      obtain ⟨e,_,a,b⟩ := (iff_bad S).mp bad
      have bound := one_lt_card.mpr ⟨e.1,a,target e,b,ne e⟩
      have size := (mem_powersetCard.mp hS).2
      omega
    simp [empty]

#print axioms bad_card

end Green39GapKeyNeighborhoods
