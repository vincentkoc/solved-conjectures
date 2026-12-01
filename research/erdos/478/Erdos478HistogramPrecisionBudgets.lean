import Erdos478WholeHistogramSamplingRisk
import Erdos478FixedAccuracySampleCounts

/-! The cutoff, interpolation tolerance and integer precision for an
entire histogram can be fixed from its target error alone. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Topology

theorem enough_precision {ε : ℝ} (pos : 0<ε) :
    ∃ (R : ℕ) (e : ℝ) (m0 : ℕ),0<e ∧ 0<m0 ∧ ∀ m≥m0,errorBudget R e m<ε := by
  obtain ⟨R,hR⟩ := exists_nat_gt (4/ε)
  let b := (R:ℝ)+1
  have bp : 0<b := by dsimp [b];positivity
  have tail : 1/b<ε/4 := by
    have a := (div_lt_iff₀ pos).mp hR
    rw [div_lt_div_iff₀ bp (by norm_num : (0:ℝ)<4)]
    dsimp [b];nlinarith
  let e := ε/(4*b)
  have ep : 0<e := div_pos pos (by positivity)
  have small : b*e=ε/4 := by dsimp [e];field_simp
  have v : Tendsto (fun m ↦ b*gridGain R e*tolerance m) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul (b*gridGain R e*2)
    simpa only [tolerance,mul_zero,mul_assoc] using h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (v.eventually_lt_const (show 0<ε/4 by positivity))
  refine ⟨R,e,max M 1,ep,by omega,?_⟩
  intro m hm
  have high := hM m (by omega)
  change b*(gridGain R e*tolerance m+e)+1/b<ε
  linarith only [small,tail,high,pos]

theorem frame_ratio {p : ℕ} (hp : 2≤p) : (frame p:ℝ)≤(p-1:ℕ)/(threshold (degree p):ℝ) := by
  have pos : 0<(threshold (degree p):ℝ) := by unfold threshold;positivity
  rw [le_div_iff₀ pos]
  have cap := degree_fits hp
  have root : frame p*frame p≤p-1 := Nat.sqrt_le (p-1)
  exact_mod_cast (Nat.mul_le_mul_left (frame p) cap).trans root

theorem histogram_risk_vanishes (N : ℕ) :
    Tendsto (fun p : ℕ ↦ (N:ℝ)*(2*Real.exp (-(frame p:ℝ)))) atTop (𝓝 0) := by
  have t := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.comp frame_grows)
  simpa only [Function.comp_apply,mul_zero,mul_assoc] using t.const_mul ((N:ℝ)*2)

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.enough_precision
#print axioms Erdos478.MultiplicitySamples.frame_ratio
#print axioms Erdos478.MultiplicitySamples.histogram_risk_vanishes
