import Mathlib

/-! # Selecting disjoint small cells from a partition with twice as many parts -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51ColouredSubbases

theorem small_classes {L k : ℕ} (hL : 0<L) (a : Fin (2*L) → ℕ) (total : ∑ i,a i=k) :
    ∃ e : Fin L ↪ Fin (2*L),∀ i,a (e i) ≤ k/L := by
  classical
  let S := univ.filter fun i => a i ≤ k/L
  let T := univ\S
  have enough : L≤S.card := by
    by_contra! bad
    have tc : T.card=2*L-S.card := by simp [T,card_sdiff_of_subset]
    have lt' (i) (hi : i∈T) : k/L+1 ≤ a i := by
      have non := (mem_sdiff.mp hi).2
      simp [S] at non
      omega
    have lo := sum_le_sum lt'
    have hi : ∑ i∈T,a i ≤ ∑ i,a i := sum_le_sum_of_subset (subset_univ _)
    have bound : L*(k/L+1) ≤ k := calc
      _ ≤ T.card*(k/L+1) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _i∈T,(k/L+1) := by simp
      _ ≤ ∑ i∈T,a i := lo
      _ ≤ k := hi.trans_eq total
    have rem := Nat.mod_lt k hL
    have eqn := Nat.mod_add_div k L
    rw [Nat.mul_add,Nat.mul_one] at bound
    omega
  let e (i : Fin L) : S := (Fintype.equivFin S).symm ⟨i.val,by
    rw [Fintype.card_coe];exact i.isLt.trans_le enough⟩
  refine ⟨⟨fun i => (e i).val,?_⟩,?_⟩
  · intro i j h
    have same : e i=e j := Subtype.ext h
    have h' := (Fintype.equivFin S).symm.injective same
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card S) => z.val) h')
  · intro i
    exact (mem_filter.mp (e i).property).2

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.small_classes
