import Green51WeightedClassDeviation

/-! # A coloring with bounded monochromatic load at every vertex -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51WeightedClasses

theorem least_load {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C]
    [DecidableEq C] (w : I → I → ℕ) (sym : ∀ u v, w u v = w v u) :
    ∃ f : I → C, ∀ i, Fintype.card C * load w f i (f i) ≤
      ∑ v ∈ univ.erase i, w i v := by
  classical
  obtain ⟨f, _, hmin⟩ := exists_min_image (univ : Finset (I → C)) (energy w) univ_nonempty
  refine ⟨f, fun i => ?_⟩
  have choice (a : C) : load w f i (f i) ≤ load w f i a := by
    have h := hmin (Function.update f i a) (mem_univ _)
    rw [update_energy w sym f i a, split_energy w sym f i] at h
    omega
  have total : ∑ a : C, load w f i a = ∑ v ∈ univ.erase i, w i v := by
    unfold load
    rw [sum_comm]
    simp
  calc
    Fintype.card C * load w f i (f i) = ∑ _a : C, load w f i (f i) := by simp
    _ ≤ ∑ a : C, load w f i a := sum_le_sum (fun a _ => choice a)
    _ = _ := total

end Green51WeightedClasses

#print axioms Green51WeightedClasses.least_load
