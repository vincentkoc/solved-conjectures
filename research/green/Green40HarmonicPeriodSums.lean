import Green40HarmonicSupportingValues

/-! # Harmonic moments over complete periods of redundancy classes -/

open Filter Finset Topology Green40 Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40HarmonicSupportingValues
open scoped Classical BigOperators

namespace Green40HarmonicPeriodSums

private theorem split_sum (u : ℕ → ℝ) (R K : ℕ) :
    (∑ d ∈ range (R*K), u d) = ∑ k ∈ range K, ∑ j : Fin R, u (j.val+R*k) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih,
      Fin.sum_univ_eq_sum_range (fun j => u (j+R*k))]
    simp only [Nat.add_comm (R*k)]

theorem summed_steps {R : ℕ} (hr : 0 < R) (m D : ℕ) :
    moment R m (shortest R D) =
      moment R m (shortest R 0) + (2^m-1)*(∑ d ∈ range D, boundary R m d) +
        2^m*(boundary R m D - boundary R m 0) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have eq := moment_step hr m d
    linarith only [eq,ih]

noncomputable def periodMoment (R m : ℕ) : ℝ :=
  (2^m-1)*∑ j : Fin R, classDensity R j.val^m/(R*m)

theorem period_limit {R m : ℕ} (hr : 0 < R) (hm : 0 < m) :
    Tendsto (fun k : ℕ => moment R m (shortest R (R*k))/(k : ℝ)) atTop (𝓝 (periodMoment R m)) := by
  have byClass := fun j : Fin R => boundary_tendsto hr hm j.val
  have inner := tendsto_finsetSum (s:=univ) (fun j _ => byClass j)
  have means := inner.cesaro
  have mean : Tendsto (fun k : ℕ => (∑ d ∈ range (R*k), boundary R m d)/(k : ℝ)) atTop
      (𝓝 (∑ j : Fin R, classDensity R j.val^m/(R*m))) := by
    simpa only [div_eq_inv_mul,split_sum] using means
  have endlim : Tendsto (fun k : ℕ => boundary R m (R*k)) atTop (𝓝 (classDensity R 0^m/(R*m))) := by
    simpa only [Nat.zero_add] using boundary_tendsto hr hm 0
  have err := ((endlim.sub_const (boundary R m 0)).const_mul ((2:ℝ)^m)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have part := ((tendsto_const_div_atTop_nhds_zero_nat (moment R m (shortest R 0))).add
    (mean.const_mul ((2:ℝ)^m-1))).add err
  rw [zero_add,add_zero] at part
  apply part.congr
  intro k
  rw [summed_steps hr m (R*k)]
  ring

#print axioms summed_steps
#print axioms period_limit
end Green40HarmonicPeriodSums
