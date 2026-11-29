import CunninghamProgressionAsymptotic
import CunninghamMovingResidualCount

/-! Adding all reduced classes gives the exact leading coefficient for
the paired fixed-divisor quotient. Seeds below the cutoff have negligible mass. -/
namespace CunninghamChain.PairedFixedDivisor
open Filter Finset Real PrimeModulusSieve PrimeSeedSieve
open scoped Topology Classical
noncomputable section

theorem subpower_boundary {z : ℕ → ℕ} (sub : Subpower z) (m : ℕ) {c : ℝ} (cp : 0<c) :
    ∀ᶠ x : ℕ in atTop, (z x:ℝ)+1 ≤ c*x/log x^m := by
  have small := (isLittleO_log_rpow_rpow_atTop (s:=1/2) (m:ℝ) (by norm_num)).bound
    (show 0<c/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,sub.2 2,eventually_ge_atTop 2] with x h pow two
  have xp : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have lp := log_pos xp
  have approx : log (x:ℝ)^m ≤ c/2*sqrt x := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg lp.le _),
      ←Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have one : (1:ℝ)≤ sqrt x := by simpa using Real.sqrt_le_sqrt xp.le
  have up : (z x:ℝ)≤ sqrt x := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast pow)
  apply (le_div_iff₀ (pow_pos lp _)).mpr
  calc
    _ ≤ (2*sqrt x)*(c/2*sqrt x) := mul_le_mul (by linarith only [up,one]) approx (pow_nonneg lp.le _) (by positivity)
    _ = _ := by linear_combination c*Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x)

set_option maxHeartbeats 800000 in
theorem paired_local_limit {z : ℕ → ℕ} (sub : Subpower z) (bv : BombieriVinogradov)
    (n H : ℕ) (large : n+2≤H) (wide : 8*(2*n)^2≤H) (width : 2*(2*n)≤H) :
    Tendsto (fun x : ℕ => ((movingSeeds n x (z x)).card:ℝ)/
      progressionMass x H (z x) (smallModulus (n+1) H) (blocked n))
      atTop (𝓝 ((primitiveClasses (n+1) H).card:ℝ)) := by
  let W := smallModulus (n+1) H
  let A := primitiveClasses (n+1) H
  let Y (x : ℕ) := progressionMass x H (z x) W (blocked n)
  have wp : 0<W := smallModulus_pos ..
  have hH : 1<H := by omega
  have one (a : ZMod W) (ha : a∈A) := progression_asymptotic sub bv hH width wide wp a (unit_of_primitive ha)
    (fun _ pr near => smallModulus_away _ _ pr near) (blocked n) (fun q pr _ => blocked_card n q pr)
    (fun q pr _ => blocked_units n q pr)
  have classes : Tendsto (fun x : ℕ => ((classSeeds n H x (z x)).card:ℝ)/Y x) atTop (𝓝 (A.card:ℝ)) := by
    have total := tendsto_finsetSum A one
    simpa only [classSeeds_card,Nat.cast_sum,Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,A,Y]
      using total
  have negligible : Tendsto (fun x : ℕ => (((movingSeeds n x (z x)).card:ℝ)-(classSeeds n H x (z x)).card)/Y x)
      atTop (𝓝 0) := by
    obtain ⟨c,cp,lower⟩ := eventual_mass_lower hH.le wide wp (blocked n) (fun q pr _ => blocked_card n q pr)
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [lower,subpower_boundary sub (2*n+1) (mul_pos (by positivity : 0<ε/2) cp),
      sub.1.eventually_ge_atTop H,sub.2 1,eventually_ge_atTop 2] with x floor edge hz zx two
    simp only [pow_one] at zx
    have xp : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
    have lp := log_pos xp
    have pos : 0<Y x := (by positivity : 0<c*x/log x^(2*n+1)).trans_le (floor _ zx)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    have loss := (moving_count_error (x:=x) large hz).trans edge
    calc
      _ ≤ _ := loss
      _ = ε/2*(c*x/log x^(2*n+1)) := by ring
      _ ≤ ε/2*Y x := mul_le_mul_of_nonneg_left (floor _ zx) (by positivity)
      _ < _ := mul_lt_mul_of_pos_right (by linarith) pos
  simpa only [sub_div,sub_add_cancel,zero_add,Y,A] using negligible.add classes

#print axioms subpower_boundary
#print axioms paired_local_limit
end
end CunninghamChain.PairedFixedDivisor
