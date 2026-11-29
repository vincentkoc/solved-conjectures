import Green51BalancedOmissionErrors
import Green51AvailableDirectionsLimit

/-! # Asymptotic coefficients for growing sets of colour and direction pairs -/

open scoped Pointwise

open Real Filter Asymptotics
open scoped Topology
namespace Green51BalancedOmissions

theorem choose_normalized (r : ℕ) :
    Tendsto (fun m : ℕ => (m.choose r:ℝ)/(m:ℝ)^r) atTop (𝓝 (1/(r.factorial:ℝ))) := by
  have nz : ∀ᶠ m : ℕ in atTop,(m:ℝ)^r/(r.factorial:ℝ)≠0 := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    positivity
  have h := ((isEquivalent_iff_tendsto_one nz).mp (isEquivalent_choose r)).div_const (r.factorial:ℝ)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have fp : 0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  dsimp
  field_simp

theorem balanced_error_limit (N K : ℕ → ℝ) (s : ℕ) (grow : Tendsto N atTop atTop)
    (small : Tendsto (fun n => K n/N n) atTop (𝓝 0))
    (cube : Tendsto (fun n => (K n+1)^3/(N n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => balanced_error (N n) (K n) s) atTop (𝓝 0) := by
  let A : ℝ := s*(2*(s:ℝ)+s+1)+4*s*(2*s)+8*s^2
  have h := ((tendsto_const_nhds (x:=(s:ℝ))).div_atTop grow).add (cube.const_mul A)
  have k := h.add (small.const_mul ((s:ℝ)/2))
  norm_num at k
  apply k.congr
  intro n
  dsimp [balanced_error,A]
  ring

theorem coefficient_limit (M : ℕ → ℕ) (a E : ℕ → ℝ) {lam : ℝ} (r : ℕ)
    (grow : Tendsto M atTop atTop)
    (mass : Tendsto (fun n => (M n:ℝ)*exp (-a n)) atTop (𝓝 lam))
    (err : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun n => ((M n).choose r:ℝ)*exp (-(r:ℝ)*a n+E n)) atTop
      (𝓝 (lam^r/(r.factorial:ℝ))) := by
  have expE := continuous_exp.continuousAt.tendsto.comp err
  have key := (((choose_normalized r).comp grow).mul (mass.pow r)).mul expE
  rw [exp_zero,mul_one,one_div,inv_mul_eq_div] at key
  apply key.congr'
  filter_upwards [grow.eventually_ge_atTop 1] with n hn
  have pos : 0<(M n:ℝ) := by exact_mod_cast (show 0<M n by omega)
  change ((M n).choose r:ℝ)/(M n:ℝ)^r*((M n:ℝ)*exp (-a n))^r*exp (E n)=_
  rw [mul_pow,←exp_nat_mul,exp_add,show (r:ℝ)*(-a n)= -(r:ℝ)*a n by ring]
  field_simp

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.choose_normalized
#print axioms Green51BalancedOmissions.balanced_error_limit
#print axioms Green51BalancedOmissions.coefficient_limit
