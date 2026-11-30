import Green40DensityCutIntervals

/-! # Limiting mass of each redundancy class below a density threshold -/

open Filter Finset Topology Green40 Green40BallVolumeGrowth Green40OptimalRedundancy
  Green40CapacityThresholds Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40HarmonicSupportingValues Green40LogarithmicScale Green40VolumeThreshold Green40DensityCutIntervals
open scoped Classical ENNReal

namespace Green40ClassCutLimits

theorem level_mono (R d : ℕ) : Monotone (level R d) := by
  have logMono : Monotone (fun n : ℕ => Real.log n) :=
    monotone_nat_of_le_succ fun n => sub_nonneg.mp (weight_nonneg n)
  intro a b hab
  unfold level
  exact sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left (logMono hab) (by positivity)) _) _

noncomputable def classWindow (R j : ℕ) (x : ℝ) : ℝ :=
  (min (Real.log x) (Real.log (2*classDensity R (j+1))) -
    min (Real.log x) (Real.log (classDensity R j)))/R

private theorem clip_identity {a b c : ℝ} (le : a≤b) :
    max a (min b c)-a = min c b - min c a := by
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem class_window_limit {R : ℕ} (hr : 0 < R) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k =>
      logMass R x (shortest R (j+R*k+1))-logMass R x (shortest R (j+R*k))) atTop
      (𝓝 (classWindow R j x)) := by
  let d := fun k => j+R*k
  let a := fun k => shortest R (d k)
  let b := fun k => shortest R (d k+1)
  let c := fun k => volumeCut R (d k) x
  have dt : Tendsto d atTop atTop := class_index_tendsto hr j
  have ap : 0 < classDensity R j := zero_lt_one.trans_le (one_le_classDensity hr j)
  have bp : 0 < classDensity R (j+1) := zero_lt_one.trans_le (one_le_classDensity hr (j+1))
  have left : Tendsto (fun k => level R (d k) (a k)) atTop (𝓝 (Real.log (classDensity R j))) :=
    level_limit ap ((shortest_unbounded hr).comp dt) (rate_tendsto hr j)
  have right : Tendsto (fun k => level R (d k) (b k)) atTop (𝓝 (Real.log (2*classDensity R (j+1)))) := by
    apply level_limit (by positivity) ((shortest_unbounded hr).comp ((tendsto_add_atTop_nat 1).comp dt))
    apply ((rate_tendsto hr (j+1)).const_mul 2).congr
    intro k
    have id : j+1+R*k=d k+1 := by dsimp [d];omega
    change 2*rate R (j+1+R*k) = _
    rw [id]
    change 2*((vol R (b k) : ℝ)/2^(d k+1)) = (vol R (b k) : ℝ)/2^(d k)
    rw [pow_succ]
    field_simp
  have cut : Tendsto (fun k => level R (d k) (c k)) atTop (𝓝 (Real.log x)) :=
    level_limit hx ((cut_up hr hx).comp dt) ((cut_rate hr hx).comp dt)
  have bound := le_of_tendsto_of_tendsto' left right (fun k => level_mono R (d k)
    (shortest_mono hr (Nat.le_succ (d k))))
  have lim := ((left.max (right.min cut)).sub left).div_const (R : ℝ)
  rw [clip_identity bound] at lim
  apply lim.congr
  intro k
  rw [window hr]
  change (max (level R (d k) (a k)) (min (level R (d k) (b k)) (level R (d k) (c k))) -
    level R (d k) (a k))/R = _
  rw [←(level_mono R (d k)).map_min,←(level_mono R (d k)).map_max]
  change (level R (d k) (clipped R (d k) x)-level R (d k) (a k))/R = _
  unfold level
  have rp : (R : ℝ) ≠ 0 := by positivity
  field_simp
  ring

#print axioms level_mono
#print axioms class_window_limit
end Green40ClassCutLimits
