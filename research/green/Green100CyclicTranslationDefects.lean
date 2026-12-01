import Mathlib

/-! A cyclic walk with a missing value can visit any fixed value at most
as often as it fails to advance by one. The proof cuts the output cycle
between the missing value and the counted value. -/

open Finset

namespace Green100CyclicTranslationDefects

variable {n : ℕ} [NeZero n]

def arc (w a z : ZMod n) : Prop := 0 < (z-w).val ∧ (z-w).val ≤ (a-w).val

theorem exit_arc (hn : 1 < n) (w a z : ZMod n) (hz : z≠w) :
    arc w a (z+1) ↔ arc w a z ∧ z≠a := by
  have x0 : 0<(z-w).val := by
    apply Nat.pos_of_ne_zero
    simpa only [ne_eq,ZMod.val_eq_zero,sub_eq_zero] using hz
  have xv := (z-w).val_lt
  have av := (a-w).val_lt
  have not_eq : z≠a ↔ (z-w).val≠(a-w).val := by
    simp [(ZMod.val_injective n).eq_iff]
  unfold arc
  rw [show z+1-w=z-w+1 by abel, ZMod.val_add, ZMod.val_one'' (by omega : n≠1),not_eq]
  by_cases wrap : (z-w).val+1=n
  · rw [wrap,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

noncomputable def fibre (g : ZMod n → ZMod n) (y : ZMod n) : Finset (ZMod n) :=
  univ.filter fun x => g x=y

noncomputable def defects (g : ZMod n → ZMod n) : Finset (ZMod n) :=
  univ.filter fun x => g (x+1)≠g x+1

theorem fibre_le_defects (hn : 1 < n) (g : ZMod n → ZMod n) (w : ZMod n)
    (missing : ∀ x,g x≠w) (a : ZMod n) : (fibre g a).card ≤ (defects g).card := by
  classical
  let inside : Finset (ZMod n) := univ.filter (fun x => arc w a (g x))
  let after : Finset (ZMod n) := univ.filter (fun x => arc w a (g (x+1)))
  let kept : Finset (ZMod n) := univ.filter (fun x => arc w a (g x+1))
  have same : after.card=inside.card := by
    change (univ.filter (fun x => arc w a (g (x+1)))).card=_
    exact card_equiv (Equiv.addRight 1) (fun x => by simp [inside])
  have cover : after ⊆ kept ∪ defects g := by
    intro x hx
    simp only [after,mem_filter,mem_univ,true_and] at hx
    by_cases agree : g (x+1)=g x+1
    · exact mem_union_left _ (by simpa [kept,← agree] using hx)
    · exact mem_union_right _ (by simpa [defects] using agree)
  have partition : inside=kept ∪ fibre g a := by
    ext x
    simp only [inside,kept,fibre,mem_filter,mem_univ,true_and,mem_union,exit_arc hn _ _ _ (missing x)]
    by_cases hit : g x=a
    · have positive : 0<(g x-w).val := by
        apply Nat.pos_of_ne_zero
        simpa only [ne_eq,ZMod.val_eq_zero,sub_eq_zero] using missing x
      simp [hit,arc,hit ▸ positive]
    · simp [hit]
  have disj : Disjoint kept (fibre g a) := by
    apply disjoint_left.mpr
    intro x hx ha
    have e := (exit_arc hn w a (g x) (missing x)).1 ((mem_filter.mp hx).2)
    exact e.2 (mem_filter.mp ha).2
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [same,partition,card_union_of_disjoint disj] at h
  omega

end Green100CyclicTranslationDefects
