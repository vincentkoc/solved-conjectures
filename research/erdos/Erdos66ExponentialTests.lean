import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Continuous ramps and one-sided polynomial bounds for a sharp cutoff.
The factor u provides an integrable envelope after the substitution u = exp(-s²). -/

open Real Polynomial Set

namespace Erdos66ExponentialTests

noncomputable def step (a u : ℝ) := if a ≤ u then (1 : ℝ) else 0

noncomputable def ramp (a b u : ℝ) :=
  min 1 (max 0 ((u - a) / (b - a))) / max a u

theorem continuous_ramp {a b : ℝ} (ap : 0 < a) :
    Continuous (ramp a b) := by
  unfold ramp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro u
    exact (ap.trans_le (le_max_left a u)).ne'

theorem ramp_bounds {a b u : ℝ} (ap : 0 < a) (ab : a < b) :
    step b u ≤ u * ramp a b u ∧ u * ramp a b u ≤ step a u := by
  by_cases before : u < a
  · have s : (u-a)/(b-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [ramp,step,not_le.mpr before,not_le.mpr (before.trans ab),max_eq_left s]
  · have au := le_of_not_gt before
    have uPos := ap.trans_le au
    have form : u * ramp a b u = min 1 (max 0 ((u-a)/(b-a))) := by
      rw [ramp,max_eq_right au]
      field_simp
    rw [form,step,step,if_pos au]
    refine ⟨?_, min_le_left _ _⟩
    split_ifs with bu
    · have one : 1 ≤ (u-a)/(b-a) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      exact le_min le_rfl (one.trans (le_max_right _ _))
    · exact le_min zero_le_one (le_max_left _ _)

theorem approximate {a b η : ℝ} (ap : 0 < a) (ab : a < b) (ep : 0 < η) :
    ∃ l h : ℝ[X], ∀ u ∈ Icc (0 : ℝ) 1,
      (step b u - 2*η*u ≤ u*l.eval u ∧ u*l.eval u ≤ step a u) ∧
      (step b u ≤ u*h.eval u ∧ u*h.eval u ≤ step a u + 2*η*u) := by
  obtain ⟨p,near⟩ := exists_polynomial_near_of_continuousOn 0 1 (ramp a b)
    (continuous_ramp ap).continuousOn η ep
  refine ⟨p-C η,p+C η,?_⟩
  intro u hu
  obtain ⟨lo,hi⟩ := ramp_bounds (u:=u) ap ab
  obtain ⟨below,above⟩ := abs_lt.mp (near u hu)
  simp only [eval_sub,eval_add,eval_C]
  have down := mul_le_mul_of_nonneg_left below.le hu.1
  have up := mul_le_mul_of_nonneg_left above.le hu.1
  constructor <;> constructor <;> linarith

end Erdos66ExponentialTests
