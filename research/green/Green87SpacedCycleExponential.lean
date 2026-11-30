import Mathlib

/-! Formal and analytic values of a cycle exponential factor at a positive
spacing. Its reciprocal supplies the exclusion of one cycle length. -/

namespace Green87SpacedCycleExponential

open Filter Topology Finset PowerSeries

noncomputable def series (j : ℕ) (hj : 0 < j) (a : ℝ) : PowerSeries ℝ :=
  expand j hj.ne' (rescale a (PowerSeries.exp ℝ))

theorem coeff_multiple (j : ℕ) (hj : 0 < j) (a : ℝ) (b : ℕ) :
    (series j hj a).coeff (j*b)=a^b/(b.factorial:ℝ) := by
  rw [series,coeff_expand_mul,coeff_rescale,coeff_exp]
  push_cast
  ring

theorem coeff_off {j u : ℕ} (hj : 0 < j) (a : ℝ) (h : ¬ j ∣ u) :
    (series j hj a).coeff u=0 := coeff_expand_of_not_dvd _ _ _ h

theorem inverse (j : ℕ) (hj : 0 < j) (a : ℝ) :
    series j hj (-a)*series j hj a=1 := by
  rw [series,series,←map_mul,exp_mul_exp_eq_exp_add,neg_add_cancel]
  simp

theorem hasSum (j : ℕ) (hj : 0 < j) (a : ℝ) :
    HasSum (fun n => (series j hj a).coeff n) (Real.exp a) := by
  let e (n : ℕ) := j*n
  have inj : Function.Injective e := fun _ _ h => Nat.eq_of_mul_eq_mul_left hj h
  apply (inj.hasSum_iff (fun u hu => coeff_off hj a (fun h => hu (by obtain ⟨q,eq⟩ := h; exact ⟨q,eq.symm⟩)))).mp
  simpa [e,Function.comp_def,coeff_multiple,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp a

end Green87SpacedCycleExponential

#print axioms Green87SpacedCycleExponential.series
#print axioms Green87SpacedCycleExponential.coeff_multiple
#print axioms Green87SpacedCycleExponential.coeff_off
#print axioms Green87SpacedCycleExponential.inverse
#print axioms Green87SpacedCycleExponential.hasSum
