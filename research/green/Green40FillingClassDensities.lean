import Green40SupportingClassDensities

/-! # Densities immediately before each supporting length -/

open Finset Filter Topology Green40 Green40BallVolumeGrowth Green40CapacityThresholds
  Green40OptimalRedundancy Green40ResidueLengthLimits Green40SupportingClassDensities
open scoped Classical ENNReal

namespace Green40FillingClassDensities

theorem minDensity_real (R N : ℕ) :
    minDensity N R=ENNReal.ofReal ((vol R N : ℝ)/2^capacity R N) := by
  rw [density_at_capacity,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

theorem supporting_value {R : ℕ} (hR : 0 < R) (d : ℕ) :
    minDensity (shortest R d) R = ENNReal.ofReal (rate R d) := by
  rw [minDensity_real,capacity_at_shortest hR]; rfl

noncomputable def beforeRate (R d : ℕ) : ℝ := 2*(vol R (shortest R d-1) : ℝ)/2^d

theorem filling_value {R d : ℕ} (hR : 0 < R) (hd : 0 < d) :
    minDensity (shortest R d-1) R = ENNReal.ofReal (beforeRate R d) := by
  rw [minDensity_real,capacity_before_shortest hR hd]
  apply congrArg ENNReal.ofReal
  unfold beforeRate
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.add_one_sub_one,pow_succ]
  ring

theorem density_bounds {R : ℕ} (hR : 0 < R) (N : ℕ) :
    ENNReal.ofReal (rate R (capacity R N)) ≤ minDensity N R ∧
    minDensity N R ≤ ENNReal.ofReal (2*rate R (capacity R N+1)) := by
  let d := capacity R N
  have lo : shortest R d ≤ N := (shortest_le_iff hR d N).mpr le_rfl
  have hi : N < shortest R (d+1) := by
    by_contra! h
    have := (shortest_le_iff hR (d+1) N).mp h
    omega
  rw [minDensity_real]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (vol_mono R lo)) (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    unfold rate
    rw [pow_succ]
    have b : (vol R N : ℝ)/2^d ≤ vol R (shortest R (d+1))/2^d :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (vol_mono R hi.le)) (by positivity)
    convert b using 1
    ring

theorem pred_tendsto : Tendsto (fun n : ℕ => n-1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b+1,fun n hn => by omega⟩

theorem beforeRate_tendsto {R : ℕ} (hR : 0 < R) (j : ℕ) :
    Tendsto (fun k => beforeRate R (j+R*k)) atTop (𝓝 (2*classDensity R j)) := by
  let d := fun k => j+R*k
  let n := fun k => shortest R (d k)
  have ut : Tendsto n atTop atTop := (shortest_unbounded hR).comp (class_index_tendsto hR j)
  have vt := pred_tendsto.comp ut
  have g := (relative_volume R).comp vt
  have lim := ((rate_tendsto hR j).const_mul (2:ℝ)).div g one_ne_zero
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [ut.eventually_ge_atTop 1] with k hk
  change (2*((vol R (n k) : ℝ)/2^(d k)))/((vol R (n k-1+1) : ℝ)/vol R (n k-1)) =
    2*(vol R (n k-1) : ℝ)/2^(d k)
  rw [Nat.sub_add_cancel hk]
  have vpos (s : ℕ) : (vol R s : ℝ) ≠ 0 := by exact_mod_cast (vol_pos R s).ne'
  field_simp [vpos]

#print axioms supporting_value
#print axioms filling_value
#print axioms density_bounds
#print axioms beforeRate_tendsto
end Green40FillingClassDensities
