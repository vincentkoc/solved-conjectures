import Green51DenseCircuitSpan

/-! # Transversality for the span of every sufficiently dense circuit translation -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Translations that send at least the specified number of circuit elements into the direction set. -/
def centers (D C : Finset G) (k : ℕ) := univ.filter fun y => k ≤ (choices D C y).card

/-- All sufficiently dense translations span one transverse space of dimension at most the rank excess. -/
theorem all_centers {D C : Finset G} (m : ShortestOddCircuit D C) (e : ℕ)
    (rank : Module.finrank F G ≤ Module.finrank F (Submodule.span F (C : Set G)) + e) :
    let Y := centers D C (4 * (e + 1) + 1)
    let K := Submodule.span F (Y : Set G)
    let W := Submodule.span F (C : Set G)
    Module.finrank F K ≤ e ∧ Disjoint K W ∧ ∀ x ∈ D, x ∈ K ⊔ W → ∃ u ∈ K, ∃ c ∈ C, x = u + c := by
  classical
  let Y := centers D C (4 * (e + 1) + 1)
  let W := Submodule.span F (C : Set G)
  obtain ⟨B, sub, bs, span, ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn F (Y : Set G)
  have room {T : Finset G} (tb : T ⊆ B) (small : T.card ≤ e + 1) (y : G) (hy : y ∈ T) :
      3 * T.card + 1 ≤ (choices D C y).card := by
    have h : y ∈ Y := sub (tb hy)
    have k : 4 * (e + 1) + 1 ≤ (choices D C y).card := (mem_filter.mp h).2
    omega
  have small : B.card ≤ e := by
    by_contra! big
    obtain ⟨T, tb, tcard⟩ := exists_subset_card_eq (show e + 1 ≤ B.card by omega)
    let V := Submodule.span F (T : Set G)
    have dim : Module.finrank F V = T.card := finrank_span_finset_eq_card (ind.mono (coe_subset.mpr tb))
    have dis := (dense_span m (room tb tcard.le)).1
    have add := Submodule.finrank_sup_add_finrank_inf_eq V W
    have ub := Submodule.finrank_le (V ⊔ W)
    change Disjoint V W at dis
    rw [dis.eq_bot, finrank_bot, add_zero] at add
    change Module.finrank F G ≤ Module.finrank F W + e at rank
    omega
  have h := dense_span m (room (Subset.rfl : B ⊆ B) (small.trans (Nat.le_succ _)))
  rw [span] at h
  exact ⟨bs ▸ small, h⟩

end Green51CircuitContraction
#print axioms Green51CircuitContraction.all_centers
#print axioms Green51CircuitContraction.centers
