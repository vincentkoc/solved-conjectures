import Green55SplitPhaseCorrelation

/-! # Correlation with a correction chosen from a finite menu of rows -/

open Finset Green55SplitPhaseCharacters Green55SplitPhaseCorrelation

namespace Green55PhaseRowMenu

variable {p m : ℕ} [NeZero p] {H : Type*} [DecidableEq H]

noncomputable def rowSet (label : Space p m → H) : Finset H := univ.image label

noncomputable def piece (label : Space p m → H) (i : H) (a : Space p m → ℂ)
    (x : Space p m) : ℂ := if label x = i then a x else 0

noncomputable def corrected (label : Space p m → H) (B : H → Space p m → ℂ)
    (A C : Space p m → ℂ) : ℂ :=
  ∑ x, ∑ y, A x * B (label x) y * C (x-y) * phase x y

theorem split (label : Space p m → H) (B : H → Space p m → ℂ) (A C : Space p m → ℂ) :
    corrected label B A C = ∑ i ∈ rowSet label, raw (piece label i A) (B i) C := by
  unfold corrected raw
  rw [sum_comm (s := rowSet label)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp [piece,ite_mul,rowSet]

theorem mass_split (label : Space p m → H) (A : Space p m → ℂ) :
    ∑ i ∈ rowSet label, mass (piece label i A) = mass A := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [piece,apply_ite (fun z : ℂ => ‖z‖^2),rowSet]

theorem menu_bound (label : Space p m → H) (B : H → Space p m → ℂ) (A C : Space p m → ℂ)
    (b : ℝ) (hb : ∀ i ∈ rowSet label, mass (B i) ≤ b) :
    ‖corrected label B A C‖^2 ≤ #(rowSet label) * (Fintype.card (V p m) * mass A * b * mass C) := by
  classical
  let R := rowSet label
  let t (i : H) := raw (piece label i A) (B i) C
  have h (i : H) (hi : i ∈ R) : ‖t i‖^2 ≤
      (Fintype.card (V p m) * mass (piece label i A) * b * mass C) := by
    apply (raw_bound (piece label i A) (B i) C).trans
    have ha : 0 ≤ mass (piece label i A) := by unfold mass; positivity
    have hc : 0 ≤ mass C := by unfold mass; positivity
    gcongr
    exact hb i hi
  rw [split]
  change ‖∑ i ∈ R, t i‖^2 ≤ _
  calc
    _ ≤ (∑ i ∈ R, ‖t i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ #R * ∑ i ∈ R, ‖t i‖^2 := by
      simpa using (sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun i => ‖t i‖))
    _ ≤ #R * ∑ i ∈ R, (Fintype.card (V p m) * mass (piece label i A) * b * mass C) := by
      gcongr
      exact h _ ‹_›
    _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum,R,mass_split]

end Green55PhaseRowMenu

#print axioms Green55PhaseRowMenu.split
#print axioms Green55PhaseRowMenu.mass_split
#print axioms Green55PhaseRowMenu.menu_bound
