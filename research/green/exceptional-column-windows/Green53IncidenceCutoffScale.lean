import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Balancing an incidence budget against the number of exceptional columns -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Filter Topology
open scoped Classical

theorem balanced_cutoff (t : ℕ → ℕ)
    (small : Tendsto (fun n:ℕ => (t n:ℝ)/((n:ℝ)*Real.sqrt n)) atTop (𝓝 0)) :
    ∃ D : ℕ → ℕ, Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0) ∧
      ∀ H : ℕ → ℕ, (∀ n, (D n+1)*H n≤t n) →
        Tendsto (fun n:ℕ => (H n:ℝ)/n) atTop (𝓝 0) := by
  let e (n:ℕ) := (t n:ℝ)/((n:ℝ)*Real.sqrt n)
  let a (n:ℕ) := Real.sqrt (e n)
  let D (n:ℕ) := ⌈a n * Real.sqrt n⌉₊
  have an (n:ℕ) : 0≤a n := Real.sqrt_nonneg _
  have en (n:ℕ) : 0≤e n := by dsimp [e]; positivity
  have al : Tendsto a atTop (𝓝 0) := by
    simpa only [a,e,Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp small
  have grow : Tendsto (fun n:ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun n:ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  refine ⟨D,?_,?_⟩
  · have up : Tendsto (fun n:ℕ => a n + (Real.sqrt n)⁻¹) atTop (𝓝 0) := by simpa using al.add inv
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ up
    filter_upwards [grow.eventually_gt_atTop 0] with n pos
    have hi := Nat.ceil_lt_add_one (mul_nonneg (an n) pos.le)
    apply (div_le_iff₀ pos).mpr
    change (⌈a n*Real.sqrt n⌉₊:ℝ)≤_
    rw [add_mul,inv_mul_cancel₀ pos.ne']
    exact hi.le
  · intro H bound
    apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ al
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
    have np : 0<(n:ℝ) := by exact_mod_cast pos
    have sp := Real.sqrt_pos.mpr np
    have defn : (t n:ℝ)= (n:ℝ)*(a n*Real.sqrt n)*a n := by
      calc
        _ = e n*((n:ℝ)*Real.sqrt n) := (div_mul_cancel₀ _ (mul_pos np sp).ne').symm
        _ = (a n)^2*((n:ℝ)*Real.sqrt n) := by rw [show (a n)^2=e n from Real.sq_sqrt (en n)]
        _ = _ := by ring
    have d : a n*Real.sqrt n≤(D n:ℝ)+1 := (Nat.le_ceil _).trans (by linarith)
    have upper : (t n:ℝ) ≤ (a n*(n:ℝ))*((D n:ℝ)+1) := by
      rw [defn]
      calc
        _ ≤ (n:ℝ)*((D n:ℝ)+1)*a n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d np.le) (an n)
        _ = _ := by ring
    have h : (H n:ℝ)*((D n:ℝ)+1)≤(t n:ℝ) := by
      rw [mul_comm]
      exact_mod_cast bound n
    apply (div_le_iff₀ np).mpr
    exact le_of_mul_le_mul_right (h.trans upper) (by positivity : 0<(D n:ℝ)+1)
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.balanced_cutoff
