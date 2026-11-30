import Green40ClassCutLimits

/-! # The logarithmic distribution function of the optimal covering density -/

open Filter Finset Topology Green40 Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40LogarithmicScale Green40VolumeThreshold Green40DensityCutIntervals Green40ClassCutLimits
open scoped Classical

namespace Green40LogarithmicCutLaw

theorem class_periodic {R : ℕ} (hr : 0 < R) (j : ℕ) :
    classDensity R (j+R) = classDensity R j := by
  have shifted := (rate_tendsto hr j).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (rate_tendsto hr (j+R))
  apply shifted.congr
  intro k
  change rate R (j+R*(k+1)) = rate R (j+R+R*k)
  congr 1
  ring

noncomputable def slice (c x : ℝ) := min (Real.log x) (Real.log (2*c)) - min (Real.log x) (Real.log c)

noncomputable def distribution (R : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then (∑ j : Fin R, slice (classDensity R j.val) x)/(R*Real.log 2) else 0

private theorem cyclic_sum {R : ℕ} {a : ℕ → ℝ} (h : a R = a 0) :
    (∑ j : Fin R, a (j.val+1)) = ∑ j : Fin R, a j.val := by
  have s := Finset.sum_range_sub a R
  rw [Finset.sum_sub_distrib,h,sub_self,sub_eq_zero] at s
  rw [Fin.sum_univ_eq_sum_range (fun i => a (i+1)),Fin.sum_univ_eq_sum_range a]
  exact s

theorem sum_window {R : ℕ} (hr : 0 < R) (x : ℝ) :
    (∑ j : Fin R, classWindow R j.val x) = (∑ j : Fin R, slice (classDensity R j.val) x)/R := by
  unfold classWindow slice
  rw [←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have eq := class_periodic hr 0
  rw [Nat.zero_add] at eq
  exact congrArg (fun t : ℝ => (t-(∑ j : Fin R, min (Real.log x) (Real.log (classDensity R j.val))))/R)
    (cyclic_sum (a:=fun j => min (Real.log x) (Real.log (2*classDensity R j))) (by rw [eq]))

theorem period_increment {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => logMass R x (start R (k+1))-logMass R x (start R k)) atTop
      (𝓝 ((∑ j : Fin R, slice (classDensity R j.val) x)/R)) := by
  rw [←sum_window hr]
  have sumlim := tendsto_finsetSum (s:=univ) (fun (i : Fin R) _ => class_window_limit hr i.val hx)
  apply sumlim.congr
  intro k
  let a := fun j => logMass R x (shortest R (j+R*k))
  have eq := Finset.sum_range_sub a R
  rw [←Fin.sum_univ_eq_sum_range (fun j => a (j+1)-a j)] at eq
  simpa only [a,start,Nat.add_right_comm _ 1,Nat.zero_add,Nat.mul_succ,Nat.add_comm R (R*k)] using eq

theorem log_mass_limit {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => logMass R x N/Real.log N) atTop (𝓝 (distribution R x)) := by
  let a := fun k => logMass R x (start R k)
  have means := (period_increment hr hx).cesaro
  have first := tendsto_const_div_atTop_nhds_zero_nat (a 0)
  have atStart : Tendsto (fun k : ℕ => a k/k) atTop (𝓝 ((∑ j : Fin R, slice (classDensity R j.val) x)/R)) := by
    have pair := means.add first
    rw [add_zero] at pair
    apply pair.congr
    intro k
    change (k : ℝ)⁻¹*(∑ i ∈ range k, (a (i+1)-a i))+a 0/k = _
    rw [Finset.sum_range_sub]
    ring
  have total := interpolate (a:=logMass R x) hr (fun _ _ _ h => mass_mono R x h) atStart
  have loglim := interpolate (a:=fun n : ℕ => Real.log n) hr (fun i j hi hij =>
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)) (log_start hr)
  have lim := total.div loglim (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have target : ((∑ j : Fin R, slice (classDensity R j.val) x)/R)/Real.log 2 = distribution R x := by
    simp only [distribution,if_pos hx,div_div]
  rw [target] at lim
  apply lim.congr'
  filter_upwards [(block_up hr).eventually_ge_atTop 1] with N hN
  change (logMass R x N/block R N)/(Real.log N/block R N) = _
  have nz : (block R N : ℝ) ≠ 0 := by positivity
  field_simp

#print axioms class_periodic
#print axioms sum_window
#print axioms period_increment
#print axioms log_mass_limit
end Green40LogarithmicCutLaw
