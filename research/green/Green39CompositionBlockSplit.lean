import Green39CompositionPolyaStep
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Conditional laws of two coordinate blocks in a uniform weak composition -/

open Finset Green39CompositionPolyaStep
open scoped Classical

namespace Green39CompositionBlockSplit

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable abbrev split (f : I ⊕ J →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp f
noncomputable abbrev leftMass (f : I ⊕ J →₀ ℕ) := ∑ i, (split f).1 i

omit [DecidableEq I] [DecidableEq J] in
theorem total (f : I ⊕ J →₀ ℕ) : (∑ a, f a) = leftMass f + ∑ j, (split f).2 j := by
  rw [Fintype.sum_sum_type]
  rfl

theorem left_le {n : ℕ} {f : I ⊕ J →₀ ℕ} (hf : f ∈ layer (I⊕J) n) : leftMass f ≤ n := by
  have h := mass.mp hf
  rw [total] at h
  omega

theorem membership (n j : ℕ) (hj : j ≤ n) (f : I ⊕ J →₀ ℕ) :
    f ∈ (layer (I⊕J) n).filter (fun g => leftMass g = j) ↔
      split f ∈ (layer I j) ×ˢ (layer J (n-j)) := by
  simp only [mem_filter, mem_product, mass, total]
  change (leftMass f + _ = n ∧ leftMass f = j) ↔ (leftMass f = j ∧ _ = n - j)
  omega

theorem row (n j : ℕ) (hj : j ≤ n) (v : (I →₀ ℕ) → (J →₀ ℕ) → ℝ) :
    (∑ f ∈ (layer (I⊕J) n).filter (fun g => leftMass g = j), v (split f).1 (split f).2) =
      ∑ x ∈ layer I j, ∑ y ∈ layer J (n-j), v x y := by
  rw [←sum_product']
  apply sum_equiv Finsupp.sumFinsuppEquivProdFinsupp
  · exact membership n j hj
  · intros
    rfl

theorem integrate (n : ℕ) (v : (I →₀ ℕ) → (J →₀ ℕ) → ℝ) :
    (∑ f ∈ layer (I⊕J) n, v (split f).1 (split f).2) =
      ∑ j ∈ range (n+1), ∑ x ∈ layer I j, ∑ y ∈ layer J (n-j), v x y := by
  have maps : ∀ f ∈ layer (I⊕J) n, leftMass f ∈ range (n+1) := fun f hf =>
    mem_range.mpr (Nat.lt_succ_of_le (left_le hf))
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j hj
  exact row n j (Nat.le_of_lt_succ (mem_range.mp hj)) v

#print axioms total
#print axioms membership
#print axioms row
#print axioms integrate

end Green39CompositionBlockSplit
