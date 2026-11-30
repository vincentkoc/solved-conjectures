import Green51CancelledRowMasks

/-! # Free coordinates of two simultaneous binary syndromes -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51CircuitTrades
open scoped Classical symmDiff
namespace Green51CircuitSwitches

variable {I V E : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E]

theorem syndrome_basis (Y : Finset I) (K : Finset V) (L : Finset E) (S : I → Finset V) (A : I → Finset E)
    (sub : ∀ i ∈ Y,S i ⊆ K) (incl : ∀ i ∈ Y,A i ⊆ L) :
    ∃ B ⊆ Y,B.card ≤ K.card + L.card ∧
      ∀ i ∈ Y \ B, ∃ W ⊆ insert i B, i ∈ W ∧ bits S W = ∅ ∧ bits A W = ∅ := by
  classical
  let free (U : Finset I) := ∀ P ⊆ U,bits S P = ∅ → bits A P = ∅ → P = ∅
  let choices := Y.powerset.filter free
  have start : ∅ ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun P h _ _ => subset_empty.mp h⟩
  obtain ⟨B,hb,best⟩ := exists_max_image choices card ⟨∅,start⟩
  obtain ⟨by',ind⟩ := mem_filter.mp hb
  have within := mem_powerset.mp by'
  have cap := zero_masks B K L S A (fun i hi => sub i (within hi)) (fun i hi => incl i (within hi))
  have trivial : cancelled B S A ⊆ {∅} := by
    intro P hp
    obtain ⟨pb,c,d⟩ := mem_filter.mp hp
    exact mem_singleton.mpr (ind P (mem_powerset.mp pb) c d)
  have small := card_le_card trivial
  rw [card_singleton] at small
  have size : B.card ≤ K.card + L.card := by
    by_contra! large
    have grow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ B.card - (K.card + L.card) by omega)
    omega
  refine ⟨B,within,size,?_⟩
  intro i hi
  obtain ⟨iy,ib⟩ := mem_sdiff.mp hi
  have bad : ¬ free (insert i B) := by
    intro good
    have test : insert i B ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset iy within),good⟩
    have bigger := best (insert i B) test
    rw [card_insert_of_notMem ib] at bigger
    omega
  unfold free at bad
  push_neg at bad
  obtain ⟨W,wb,sw,aw,nonempty⟩ := bad
  refine ⟨W,wb,?_,sw,aw⟩
  by_contra miss
  apply nonempty.ne_empty
  exact ind W (fun x hx => (mem_insert.mp (wb hx)).resolve_left (fun e => miss (e ▸ hx))) sw aw

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.syndrome_basis
