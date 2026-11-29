import Erdos478SparsePhaseCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A power-law upper tail for the fraction of poor factorial phases -/
namespace Erdos478.SpacedPhases
open Real Filter
open scoped Topology
noncomputable section

/-- An explicit leading factor at the full window-to-modulus ratio. -/
def tailFactor (β r : ℝ) := (r/(r-2))*exp (4*β*(log r/(r-2)))

theorem tailFactor_tends_one (β : ℝ) : Tendsto (tailFactor β) atTop (𝓝 1) := by
  have inv : Tendsto (fun r : ℝ => 2/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ratio : Tendsto (fun r : ℝ => r/(r-2)) atTop (𝓝 1) := by
    have den := (tendsto_const_nhds (x:= (1:ℝ))).sub inv
    have recip := den.inv₀ (by norm_num : (1:ℝ)-0≠0)
    simp only [sub_zero,inv_one] at recip
    apply recip.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    field_simp
  have logpart : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have law := logpart.mul ratio
  simp only [zero_mul] at law
  have logadj : Tendsto (fun r : ℝ => log r/(r-2)) atTop (𝓝 0) := by
    apply law.congr'
    filter_upwards [eventually_gt_atTop (2:ℝ)] with r hr
    field_simp
  change Tendsto (fun r : ℝ => r/(r-2)*exp (4*β*(log r/(r-2)))) atTop (𝓝 1)
  simpa only [Function.comp_apply,mul_zero,exp_zero,mul_one] using
    ratio.mul (((Real.continuous_exp.tendsto (4*β*0)).comp (tendsto_const_nhds.mul logadj)) :
      Tendsto (fun r : ℝ => exp (4*β*(log r/(r-2)))) atTop (𝓝 (exp (4*β*0))))

theorem ratio_bounds {h m : ℕ} (hm : 0<m) (size : 4≤(h:ℝ)/m) :
    let k := h/m-1
    2≤h/m ∧ (h:ℝ)/m-2≤k := by
  have pm : (0:ℝ)<m := by exact_mod_cast hm
  have h4 : 4*m≤h := by exact_mod_cast (le_div_iff₀ pm).mp size
  have big : 4≤h/m := (Nat.le_div_iff_mul_le hm).mpr h4
  have up : (h:ℝ)/m<((h/m:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ pm).mpr
    exact_mod_cast (show h<(h/m+1)*m by simpa only [Nat.mul_comm m] using Nat.lt_mul_div_succ h hm)
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega : 1≤h/m),Nat.cast_one]
  linarith

/-- Uniform in the prime, the window start and the modulus; the leading factor tends to one. -/
theorem phase_tail {p b h m : ℕ} (hp : p.Prime) (hm : 0<m) (fit : b+h≤p)
    {β : ℝ} (hb : 0≤β) (size : 4≤(h:ℝ)/m) :
    let r := (h:ℝ)/m
    ((lowOffsets p b h m (β*log r)).card:ℝ)/m ≤ tailFactor β r*r^(2*β-1) := by
  let r := (h:ℝ)/m
  let k := h/m-1
  let N : ℝ := (lowOffsets p b h m (β*log r)).card
  have pm : (0:ℝ)<m := by exact_mod_cast hm
  have posr : 0<r := by change 4≤r at size;linarith
  have posd : 0<r-2 := by change 4≤r at size;linarith
  obtain ⟨big,lower⟩ := ratio_bounds hm size
  change r-2≤(k:ℝ) at lower
  have pk := posd.trans_le lower
  have logpos : 0≤log r := log_nonneg (by change 4≤r at size;linarith)
  have exactBound := sparse_class_count hp hm fit big (β*log r)
  change N*k≤m*exp (2*((k:ℝ)+2)*(β*log r)/k) at exactBound
  have arg : 2*((k:ℝ)+2)*(β*log r)/k=log r*(2*β)+4*β*log r/k := by field_simp;ring
  have factor := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hb) logpos) posd lower
  have expr := mul_le_mul_of_nonneg_left (exp_le_exp.mpr factor) (exp_pos (log r*(2*β))).le
  rw [arg,exp_add] at exactBound
  have ek := exactBound.trans (mul_le_mul_of_nonneg_left expr pm.le)
  have Nd : N*(r-2)≤N*k := mul_le_mul_of_nonneg_left lower (by dsimp [N];positivity)
  change N/m≤tailFactor β r*r^(2*β-1)
  rw [tailFactor,rpow_sub_one posr.ne',rpow_def_of_pos posr]
  rw [show 4*β*(log r/(r-2))=4*β*log r/(r-2) by ring]
  apply (div_le_iff₀ pm).mpr
  have last := (le_div_iff₀ posd).mpr (Nd.trans ek)
  convert last using 1
  field_simp

#print axioms phase_tail
#print axioms tailFactor_tends_one
end
end Erdos478.SpacedPhases
