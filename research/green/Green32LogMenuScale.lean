import Mathlib

/-! # Uniform logarithmic parameters for menus of cyclic dilations -/

namespace Green32LogMenuScale

open Filter Real
open scoped Topology

noncomputable def logMass (p M : ℕ) := log ((p.sqrt:ℝ)*M)
noncomputable def blocks (p M : ℕ) := ⌈logMass p M⌉₊
noncomputable def window (c : ℝ) (p M : ℕ) := ⌊c*((p:ℝ)/p.sqrt)*logMass p M⌋₊

theorem sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr;intro m
  filter_upwards [eventually_ge_atTop (m^2)] with p hp
  exact Nat.le_sqrt'.mpr hp

theorem polynomial_small : ∀ᶠ x : ℝ in atTop,320*x^4 ≤ exp (x/4) := by
  have small := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (1/4) (by norm_num)
  have limit : Tendsto (fun x : ℝ => 320*x^4*exp (-(1/4)*x)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := (320:ℝ))).mul small
  filter_upwards [limit.eventually_le_const (by norm_num : (0:ℝ)<1)] with x hx
  have eq : -(1/4:ℝ)*x = -(x/4) := by ring
  rw [eq,exp_neg,←div_eq_mul_inv] at hx
  simpa using (div_le_iff₀ (exp_pos _)).mp hx

theorem envelope (B : ℝ) : ∀ᶠ p : ℕ in atTop,∀ M : ℕ,0<M → M≤p →
    4≤p.sqrt ∧ B≤logMass p M ∧ 1≤logMass p M ∧ 20*(blocks p M)^4 ≤ p.sqrt ∧
      ((blocks p M):ℝ)≤2*logMass p M := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp polynomial_small
  have base : Tendsto (fun p : ℕ => log (p.sqrt:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp sqrt_top)
  filter_upwards [sqrt_top.eventually_ge_atTop 4,base.eventually_ge_atTop (max (max B 1) x₀)] with p hp hbase
  intro M hm small
  let k := p.sqrt
  let x := logMass p M
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<p.sqrt)
  have Mone : 1≤(M:ℝ) := by exact_mod_cast hm
  have xlo : log (k:ℝ) ≤ x := log_le_log kp (by dsimp [x,logMass,k];nlinarith only [mul_le_mul_of_nonneg_left Mone kp.le])
  have first : max (max B 1) x₀ ≤ x := hbase.trans xlo
  have one : 1≤x := by exact (le_max_right B 1).trans ((le_max_left _ _).trans first)
  have xx := hx₀ x ((le_max_right _ _).trans first)
  have high : (M:ℝ) ≤ (k:ℝ)^3 := by
    have hg : p < (k+1)^2 := Nat.lt_succ_sqrt' p
    have h4 : 4≤k := hp
    have c : (k+1)^2 ≤ k^3 := calc
      _ ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (k^2) h4]
    exact_mod_cast small.trans (hg.le.trans c)
  have px : x≤4*log (k:ℝ) := by
    have g := log_le_log (mul_pos kp (by positivity : 0<(M:ℝ))) (mul_le_mul_of_nonneg_left high kp.le)
    change log ((k:ℝ)*M)≤_
    simpa [show (k:ℝ)*k^3=k^4 by ring,log_pow] using g
  have ek : exp (x/4) ≤ k := (exp_le_exp.mpr (by linarith : x/4≤log (k:ℝ))).trans_eq (exp_log kp)
  have twice : (blocks p M:ℝ) ≤ 2*x := by
    have hz := Nat.ceil_lt_add_one (show 0≤x by linarith)
    change (⌈x⌉₊:ℝ) ≤ _;linarith
  have count : 20*(blocks p M:ℝ)^4 ≤ k := by
    have up : (blocks p M:ℝ)^4 ≤ (2*x)^4 := by gcongr
    nlinarith only [up,xx,ek]
  exact ⟨hp,(le_max_left B 1).trans ((le_max_left _ _).trans first),one,by exact_mod_cast count,twice⟩

end Green32LogMenuScale

#print axioms Green32LogMenuScale.envelope
