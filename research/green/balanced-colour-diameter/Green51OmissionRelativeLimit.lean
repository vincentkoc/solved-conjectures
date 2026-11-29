import Green51ConditionalOmissionProbability

/-! # Relative avoidance probability in varying binary groups -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

theorem relative_probability_limit {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module (ZMod 2) (V n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (A T : (n : ℕ) → Finset (V n)) (k : ℕ → ℕ) (c r : ℕ)
    (grow : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (sparse : Tendsto (fun n => (k n:ℝ)^3/(Fintype.card (V n):ℝ)^2) atTop (𝓝 0))
    (ok : ∀ᶠ n in atTop, 0∉T n ∧ (T n).card=r ∧ 1≤k n ∧
      Fintype.card (V n)-(A n).card≤c*k n ∧ 2*(c+r+1)*k n≤Fintype.card (V n)) :
    Tendsto (fun n => exp ((r:ℝ)*k n*((k n:ℝ)-1)/(2*Fintype.card (V n))) *
      omission_rate (A n) (T n) (k n)) atTop (𝓝 1) := by
  let p := fun n => omission_rate (A n) (T n) (k n)
  let u := fun n => (r:ℝ)*k n*((k n:ℝ)-1)/(2*Fintype.card (V n))
  let B : ℝ := r*((c:ℝ)+r+1)+4*r*c+8*r^2
  have bound : ∀ᶠ n in atTop, 0<p n ∧ |log (p n)+u n| ≤
      r/(Fintype.card (V n):ℝ)+B*((k n:ℝ)^3/(Fintype.card (V n):ℝ)^2) := by
    filter_upwards [ok] with n h
    obtain ⟨nz,sz,kp,used,room⟩ := h
    rw [←sz] at room
    simpa only [sz,mul_div_assoc,p,u,B] using conditional_log_probability (A n) (T n) nz (k n) c kp used room
  have zero : Tendsto (fun n => (r:ℝ)/(Fintype.card (V n):ℝ)+B*((k n:ℝ)^3/(Fintype.card (V n):ℝ)^2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(r:ℝ))).div_atTop grow |>.add (sparse.const_mul B)
  have small : Tendsto (fun n => log (p n)+u n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) (bound.mono fun n h => h.2) zero
  have result := continuous_exp.continuousAt.tendsto.comp small
  rw [exp_zero] at result
  apply result.congr'
  filter_upwards [bound] with n h
  change exp (log (p n)+u n) = exp (u n)*p n
  rw [exp_add,exp_log h.1,mul_comm]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.relative_probability_limit
