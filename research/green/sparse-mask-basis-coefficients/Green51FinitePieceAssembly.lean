import Green51TranslateSafePieces

/-! # Repairing a finite family of missing regions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51MaskLift

variable {V I : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V] [DecidableEq I]

theorem assemble (two : ∀ v : V,v+v=0) (D B : Finset V) (safe : Disjoint (B+B) D)
    (T : Finset I) (P : I → Finset V) (L : ℕ) (sizes : ∀ i ∈ T,(P i).card ≤ L)
    (good : ∀ i ∈ T,Disjoint (P i+P i) D)
    (room : D.card*(B.card+T.card*L)*L < Fintype.card V) :
    ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card+T.card*L ∧ Disjoint (C+C) D ∧
      ∀ i ∈ T,P i+P i ⊆ C+C := by
  induction T using Finset.induction_on with
  | empty => exact ⟨B,Subset.rfl,by simp,safe,by simp⟩
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at room ⊢
    have step : B.card+T.card*L ≤ B.card+(T.card+1)*L := by rw [Nat.add_mul,one_mul];omega
    have fit := (Nat.mul_le_mul_right L (Nat.mul_le_mul_left D.card step)).trans_lt room
    obtain ⟨S,inc,cap,sd,cov⟩ := ih (fun j h => sizes j (mem_insert_of_mem h))
      (fun j h => good j (mem_insert_of_mem h)) fit
    have sz := sizes i (mem_insert_self ..)
    have next := (Nat.mul_le_mul (Nat.mul_le_mul_left D.card cap) sz).trans_lt fit
    obtain ⟨C,sc,cc,clean,extra⟩ := adjoin_piece two D S (P i) sd (good i (mem_insert_self ..)) next
    refine ⟨C,inc.trans sc,?_,clean,?_⟩
    · rw [Nat.add_mul,one_mul];omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact extra
      · exact (cov j h).trans (add_subset_add sc sc)

end Green51MaskLift

#print axioms Green51MaskLift.assemble
