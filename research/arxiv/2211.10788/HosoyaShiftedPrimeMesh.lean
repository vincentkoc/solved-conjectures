import CunninghamMomentPrimeSavings
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! One integer root controls the three divisor ranges. The normalized
rounding errors vanish relative to the prime sample. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Real Topology CunninghamChain.OrbitMoments
open scoped Asymptotics
noncomputable section

abbrev mesh := Nat.nthRoot 16

theorem mesh_top : Tendsto mesh atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  exact (eventually_ge_atTop (n^16)).mono fun x hx => (Nat.le_nthRoot_iff (by decide : 16≠0)).mpr hx

theorem mesh_lower (x : ℕ) : mesh x^16≤x := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))

theorem mesh_upper {x : ℕ} (hx : 1≤ mesh x) : x≤65536*(mesh x)^16 := by
  have u := (Nat.lt_pow_nthRoot_add_one (by decide : 16≠0) x).le
  apply u.trans
  change (mesh x+1)^16≤_
  simpa only [mul_pow,show (2:ℕ)^16=65536 by decide] using Nat.pow_le_pow_left (by omega : mesh x+1≤2*mesh x) 16

theorem mesh_level (x : ℕ) : mesh x^2*mesh x^2 ≤ ⌊(x:ℝ)^(1/4:ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast
  have e : (0:ℝ)<(4:ℝ) := by norm_num
  rw [←Real.rpow_le_rpow_iff (z:=(4:ℝ)) (by positivity) (rpow_nonneg (by positivity) _) e,
    ←Real.rpow_mul (by positivity),show (1/4:ℝ)*4=1 by norm_num,rpow_one,show ((mesh x:ℝ)^2*(mesh x:ℝ)^2)^(4:ℝ)=((mesh x:ℝ)^2*(mesh x:ℝ)^2)^4 from Real.rpow_natCast ..]
  norm_cast
  convert mesh_lower x using 1 <;> ring

theorem mesh_error : Tendsto (fun x : ℕ => ((x:ℝ)+1)/(mesh x:ℝ)/x.primeCounting) atTop (𝓝 0) := by
  let T := fun x : ℕ => (mesh x:ℝ)
  have top : Tendsto T atTop atTop := tendsto_natCast_atTop_atTop.comp mesh_top
  have loglim : Tendsto (fun x => log (T x)/T x) atTop (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp top
  have clr : Tendsto (fun x => log (65536:ℝ)/T x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  have bl := (clr.add (loglim.const_mul 16)).const_mul 8
  simp only [mul_zero,add_zero] at bl
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ bl
  have grow : Tendsto (fun x : ℕ => (x:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
    mesh_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with x logsmall tp xp
  have xp' : (2:ℝ)≤x := by exact_mod_cast xp
  have tp' : (0:ℝ)<T x := by dsimp [T];exact_mod_cast (show 0< mesh x by omega)
  have pp : 0<(x.primeCounting:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero fun eq => by have := Nat.primeCounting_eq_zero_iff.mp eq;omega
  have ch := (div_le_iff₀ (log_pos (by linarith : (1:ℝ)<x))).mp (Chebyshev.pi_ge x)
  have sm : log ((x:ℝ)+1)≤1/8*((x:ℝ)+1) := by simpa [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : 1≤(x:ℝ)+1)),abs_of_nonneg (by linarith : 0≤(x:ℝ)+1)] using logsmall
  have lb : (x:ℝ)+1≤8*x.primeCounting*log x := by nlinarith [mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9] : (1:ℝ)/2≤log 2) (Nat.cast_nonneg (α:=ℝ) x)]
  have ub := log_le_log (by linarith : (0:ℝ)<x) (show (x:ℝ)≤65536*(T x)^16 by dsimp [T];exact_mod_cast mesh_upper tp)
  rw [log_mul (by norm_num) (pow_ne_zero _ tp'.ne'),log_pow] at ub
  change ((x:ℝ)+1)/T x/x.primeCounting≤8*(log 65536/T x+16*(log (T x)/T x))
  rw [div_le_iff₀ pp]
  field_simp [tp'.ne']
  norm_num at ub
  nlinarith only [lb,mul_le_mul_of_nonneg_left ub pp.le]

#print axioms mesh_level
#print axioms mesh_error
end
end Arxiv.«2211.10788».ShiftedPrimeTails
