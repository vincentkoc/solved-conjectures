import Mathlib

/-! # Finite sets of prescribed size with a one-point forward boundary -/

open Finset
open scoped Classical

namespace Green39OneStepBoundaries

theorem prescribed {G : Type*} [Fintype G] [DecidableEq G] (f : G → G) {m : ℕ}
    (fit : m ≤ Fintype.card G) :
    ∃ W : Finset G, W.card=m ∧ ((W.image f)\W).card ≤ 1 := by
  classical
  induction m with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨W,wc,thin⟩ := ih (by omega)
    let D := (W.image f)\W
    have pick : ∃ x ∉ W, D ⊆ {x} := by
      by_cases empty : D=∅
      · obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card (s:=W) (t:=univ) (by rw [wc,card_univ];omega)
        exact ⟨x,out,by simp [empty]⟩
      · obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
        exact ⟨x,(mem_sdiff.mp hx).2,fun t ht => mem_singleton.mpr (card_le_one.mp thin t ht x hx)⟩
    obtain ⟨x,hx,cut⟩ := pick
    refine ⟨insert x W,by simp [hx,wc],?_⟩
    apply le_trans (card_le_card (t:={f x}) ?_) (by simp)
    intro t ht
    obtain ⟨pre,away⟩ := mem_sdiff.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp pre
    rcases mem_insert.mp ha with rfl|old
    · exact mem_singleton_self _
    · have outside : f a ∉ W := fun h => away (mem_insert_of_mem h)
      have hit := cut (mem_sdiff.mpr ⟨mem_image_of_mem _ old,outside⟩)
      exact False.elim (away (mem_insert.mpr (Or.inl (mem_singleton.mp hit))))

#print axioms prescribed

end Green39OneStepBoundaries
