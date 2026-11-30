import Green40HarmonicPeriodSums
import Green40DensityEndpoints

/-! # The logarithmic length scale of complete redundancy periods -/

open Filter Topology Green40 Green40DensityEndpoints Green40OptimalRedundancy
  Green40CapacityThresholds Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40FillingClassDensities Green40ResidueDensityEndpoints Green40HarmonicSupportingValues
open scoped Classical ENNReal

namespace Green40LogarithmicScale

theorem one_le_classDensity {R : ℕ} (hr : 0 < R) (j : ℕ) : 1 ≤ classDensity R j := by
  apply ENNReal.one_le_ofReal.mp
  apply ge_of_tendsto' (ENNReal.tendsto_ofReal (rate_tendsto hr j))
  intro k
  rw [←supporting_value hr]
  exact sphere_bound ..

theorem coefficient_pos {R : ℕ} (hr : 0 < R) (j : ℕ) : 0 < coefficient R j := by
  have hn : 0 ≤ coefficient R j := ge_of_tendsto' (normalized_tendsto hr j) (fun _ => by positivity)
  apply lt_of_le_of_ne hn
  intro z
  have h := one_le_classDensity hr j
  simp [classDensity,←z,zero_pow hr.ne'] at h
  linarith

noncomputable def start (R k : ℕ) := shortest R (R*k)
noncomputable def block (R N : ℕ) := capacity R N / R

theorem start_up {R : ℕ} (hr : 0 < R) : Tendsto (start R) atTop atTop := by
  change Tendsto (fun k => shortest R (R*k)) atTop atTop
  simpa only [Function.comp_def,Nat.zero_add] using
    (shortest_unbounded hr).comp (class_index_tendsto hr 0)

theorem block_up {R : ℕ} (hr : 0 < R) : Tendsto (block R) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro K
  obtain ⟨N,hN⟩ := tendsto_atTop_atTop.mp (capacity_unbounded hr) (K*R)
  exact ⟨N,fun n hn => (Nat.le_div_iff_mul_le hr).mpr (hN n hn)⟩

theorem brackets {R : ℕ} (hr : 0 < R) (N : ℕ) :
    start R (block R N) ≤ N ∧ N < start R (block R N+1) := by
  let d := capacity R N
  have id := Nat.mod_add_div d R
  have rem := Nat.mod_lt d hr
  constructor
  · apply (shortest_le_iff hr ..).mpr
    change R*(d/R) ≤ d
    omega
  · by_contra! h
    have ub := (shortest_le_iff hr _ N).mp h
    change R*(d/R+1) ≤ d at ub
    rw [Nat.mul_succ] at ub
    omega

theorem log_start {R : ℕ} (hr : 0 < R) :
    Tendsto (fun k : ℕ => Real.log (start R k)/(k : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have norm : Tendsto (fun k : ℕ => (start R k : ℝ)/2^k) atTop (𝓝 (coefficient R 0)) := by
    simpa only [start,Nat.zero_add] using normalized_tendsto hr 0
  have loglim := norm.log (coefficient_pos hr 0).ne'
  have vanish := loglim.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim := vanish.add_const (Real.log 2)
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [(start_up hr).eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)] with k hk hk'
  have sn : (start R k : ℝ) ≠ 0 := by positivity
  have kn : (k : ℝ) ≠ 0 := by positivity
  change Real.log ((start R k : ℝ)/2^k)/k+Real.log 2=_
  rw [Real.log_div sn (by positivity),Real.log_pow]
  field_simp
  ring

theorem shift_scale {a : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun k : ℕ => a k/k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => a (k+1)/k) atTop (𝓝 c) := by
  have extra := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
  rw [add_zero] at extra
  have lim := (h.comp (tendsto_add_atTop_nat 1)).mul extra
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  change (a (k+1)/((k+1 : ℕ) : ℝ))*(1+1/k) = _
  rw [Nat.cast_add_one]
  have nz : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- Interpolation applies to functions eventually nondecreasing in length.
Discarding an initial finite interval also allows the usual real logarithm. -/
theorem interpolate {R : ℕ} (hr : 0 < R) {a : ℕ → ℝ} {c : ℝ}
    (mono : ∀ i j : ℕ, 0 < i → i ≤ j → a i ≤ a j)
    (lim : Tendsto (fun k : ℕ => a (start R k)/k) atTop (𝓝 c)) :
    Tendsto (fun N => a N / block R N) atTop (𝓝 c) := by
  have up := block_up hr
  have left := lim.comp up
  have right := (shift_scale (a:=fun k => a (start R k)) lim).comp up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [((start_up hr).comp up).eventually_ge_atTop 1] with N hN
    exact div_le_div_of_nonneg_right (mono _ _ hN (brackets hr N).1) (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact div_le_div_of_nonneg_right (mono _ _ hN (brackets hr N).2.le) (by positivity)

#print axioms one_le_classDensity
#print axioms coefficient_pos
#print axioms log_start
#print axioms interpolate
end Green40LogarithmicScale
