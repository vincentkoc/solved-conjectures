import CunninghamMovingHeightMass
import CunninghamPrimeProjectionApproximation

/-! Growth and mean bounds at any height bounded by a fixed power of log log x. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology OrbitMoments PrivateFactors
noncomputable section

theorem height_power_size (A : ℕ) : ∀ᶠ x : ℕ in atTop,∀ H : ℕ,
    (H:ℝ)≤(loglogN x)^A → 2^H≤x := by
  have slow := isLittleO_rpow_exp_atTop (A:ℝ)
  filter_upwards [loglog_top.eventually (slow.bound (by norm_num : (0:ℝ)<1)),
    loglog_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with x low lp hx
  intro H height
  have lg : 0<log (x:ℝ) := log_pos (by exact_mod_cast (show 1<x by omega))
  have ex : exp (loglogN x)=log x := Real.exp_log lg
  have lb : (loglogN x)^A ≤ log x := by
    simpa only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (by linarith : 0≤loglogN x) A),
      abs_of_pos (exp_pos _),one_mul,ex,abs_of_pos lg] using low
  have lm : (H:ℝ)*log 2≤log x := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) H)
    linarith [height.trans lb]
  have power := exp_le_exp.mpr lm
  rw [mul_comm,←Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_natCast,Real.exp_log (by positivity)] at power
  exact_mod_cast power

theorem height_center (A : ℕ) {s : ℝ} (sp : 0<s) (C : ℝ) :
    ∀ᶠ x : ℕ in atTop,∀ H : ℕ,(H:ℝ)≤(loglogN x)^A →
      C+log (2*(H:ℝ)+1)<(loglogN x)^s/2 := by
  let L := loglogN
  have pg := (tendsto_rpow_atTop sp).comp loglog_top
  have loglim := (isLittleO_log_rpow_atTop sp).tendsto_div_nhds_zero.comp loglog_top
  have cst : Tendsto (fun x => (C+log 3)/(L x)^s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop pg
  have lim := cst.add (loglim.const_mul (A:ℝ))
  rw [mul_zero,add_zero] at lim
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1/2),loglog_top.eventually_ge_atTop 1] with x small lp
  intro H height
  have pos : 0<L x := by dsimp [L];linarith
  have pw : 1≤(L x)^A := one_le_pow₀ lp
  have ub : 2*(H:ℝ)+1≤3*(L x)^A := by change (H:ℝ)≤(L x)^A at height;linarith
  have le := log_le_log (by positivity : 0<2*(H:ℝ)+1) ub
  rw [log_mul (by norm_num) (pow_pos pos A).ne',log_pow] at le
  change (C+log 3)/(L x)^s+(A:ℝ)*(log (L x)/(L x)^s)<1/2 at small
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ (rpow_pos_of_pos pos s)] at small
  change C+log (2*(H:ℝ)+1)<(L x)^s/2
  linarith

theorem moving_site_size (A : ℕ) {h : ℕ} (hp : 0<h) :
    ∀ᶠ x : ℕ in atTop,∀ H : ℕ,(H:ℝ)≤(loglogN x)^A →
      ∀ p∈x.primesLE,∀ b : Bool,∀ i≤H,site b p i≤(rootCut h x)^(2*(2*h+1)) := by
  filter_upwards [height_power_size A,rootCut_size hp] with x bound sz
  intro H height p hp b i le
  obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hp
  have eq := term_affine b pr.pos i
  change (site b p i:ℤ)=_ at eq
  have one : 1≤(2:ℤ)^i := one_le_pow₀ (by decide)
  have up : (site b p i:ℤ)≤(2:ℤ)^i*(p+1) := by cases b <;> simp [intercept] at eq <;> linarith
  have two := (Nat.pow_le_pow_right (by decide : 0<2) le).trans (bound H height)
  calc
    _ ≤ 2^i*(p+1) := by exact_mod_cast up
    _ ≤ (rootCut h x)^(2*h+1)*(rootCut h x)^(2*h+1) :=
      Nat.mul_le_mul (two.trans (Nat.le_succ x |>.trans sz.2.2)) ((Nat.succ_le_succ px).trans sz.2.2)
    _ = _ := by rw [←pow_add];congr 1;omega

#print axioms height_center
#print axioms moving_site_size
end
end CunninghamChain.OrbitConcentration
