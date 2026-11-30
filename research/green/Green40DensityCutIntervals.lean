import Green40VolumeThreshold

/-! # Exact logarithmic mass below a threshold on one redundancy interval -/

open Finset Filter Topology Green40 Green40BallVolumeGrowth Green40OptimalRedundancy
  Green40CapacityThresholds Green40FillingClassDensities Green40ResidueLengthLimits
  Green40HarmonicSupportingValues Green40VolumeThreshold
open scoped Classical ENNReal

namespace Green40DensityCutIntervals

noncomputable def logWeight (n : ℕ) : ℝ := Real.log (n+1 : ℕ)-Real.log n

noncomputable def logMass (R : ℕ) (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if (minDensity n R).toReal ≤ x then logWeight n else 0

noncomputable def clipped (R d : ℕ) (x : ℝ) :=
  max (shortest R d) (min (shortest R (d+1)) (volumeCut R d x))

theorem weight_nonneg (n : ℕ) : 0 ≤ logWeight n := by
  cases n with
  | zero => simp [logWeight]
  | succ k =>
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (k+1))

theorem mass_mono (R : ℕ) (x : ℝ) : Monotone (logMass R x) := by
  intro a b h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => by split_ifs <;> first | exact weight_nonneg i | exact le_rfl)

theorem filtered_window {R : ℕ} (hr : 0 < R) (d : ℕ) (x : ℝ) :
    (Ico (shortest R d) (shortest R (d+1))).filter (fun i => (minDensity i R).toReal ≤ x) =
      Ico (shortest R d) (clipped R d x) := by
  let a := shortest R d
  let b := shortest R (d+1)
  let z := clipped R d x
  have ok (i : ℕ) (lo : a ≤ i) (hi : i < b) :
      (minDensity i R).toReal ≤ x ↔ i < volumeCut R d x := by
    rw [minDensity_real,plateau hr lo hi,ENNReal.toReal_ofReal (by positivity),
      div_le_iff₀ (by positivity),before_cut_iff hr]
  have cut : (Ico a b).filter (fun i => (minDensity i R).toReal ≤ x) = Ico a z := by
    ext i
    simp only [mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨lo,hi⟩,val⟩
      have hit := (ok i lo hi).mp val
      change a ≤ i ∧ i < max a (min b (volumeCut R d x))
      omega
    · rintro ⟨lo,hi⟩
      change i < max a (min b (volumeCut R d x)) at hi
      have lt : i<b := by omega
      exact ⟨⟨lo,lt⟩,(ok i lo lt).mpr (by omega)⟩
  exact cut

theorem window {R : ℕ} (hr : 0 < R) (d : ℕ) (x : ℝ) :
    logMass R x (shortest R (d+1))-logMass R x (shortest R d) =
      Real.log (clipped R d x)-Real.log (shortest R d) := by
  let a := shortest R d
  let b := shortest R (d+1)
  let z := clipped R d x
  have ord : a ≤ b := shortest_mono hr (Nat.le_succ d)
  have az : a ≤ z := le_max_left ..
  have cut := filtered_window hr d x
  let w := fun i => if (minDensity i R).toReal ≤ x then logWeight i else 0
  have id := Finset.sum_range_add_sum_Ico w ord
  change (∑ i ∈ range b, w i) - (∑ i ∈ range a, w i) = _
  rw [←id,add_sub_cancel_left]
  change (∑ i ∈ Ico a b, if (minDensity i R).toReal ≤ x then logWeight i else 0) = _
  rw [←Finset.sum_filter,cut]
  rw [Finset.sum_Ico_eq_sub _ az]
  simp only [logWeight,Finset.sum_range_sub (fun i : ℕ => Real.log i)]
  ring

#print axioms mass_mono
#print axioms filtered_window
#print axioms window
end Green40DensityCutIntervals
