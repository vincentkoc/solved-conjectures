import ThetaHardyBetaMass
import ThetaHardyLatticeEnvelope

/-! The binomial masses are exact beta-density interval masses under the substitution u=n⁻ᵈ. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaHardyBetaCells
open ThetaHardyBinomialWeights ThetaHardyEndpointWeights ThetaHardyEndpointBlocks ThetaHardyLatticeEnvelope
open ThetaHardyBetaMass

lemma change_power {d b : ℝ} (hd : 0<d) {n : ℕ} (hn : 0<n) :
    multiplier d n^(b/d)=(n:ℝ)^(-b) := by
  rw [multiplier_form hn,←rpow_mul (Nat.cast_nonneg n)]
  congr 1;field_simp

lemma adjacent {b : ℝ} (hb : 0<b) {n : ℕ} (hn : 0<n) :
    (n:ℝ)^(-b)≤2^b*(↑(n+1):ℝ)^(-b) := by
  have np : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have H := rpow_le_rpow_of_nonpos (show (0:ℝ)<↑(n+1) by positivity)
    (show (↑(n+1):ℝ)≤2*n by exact_mod_cast (by omega : n+1≤2*n)) (neg_nonpos.mpr hb.le)
  have h := mul_le_mul_of_nonneg_left H (rpow_nonneg (by norm_num : (0:ℝ)≤2) b)
  rw [mul_rpow (by norm_num : (0:ℝ)≤2) np.le,rpow_neg (by norm_num : (0:ℝ)≤2),←mul_assoc,
    mul_inv_cancel₀ (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) b).ne',one_mul] at h
  exact h

lemma step_mass (d : ℝ) (j n : ℕ) : step (j+1) d n=
    ∫ u in multiplier d (n+1)..multiplier d n,density j u := by
  rw [total_density,step,weight,weight,loss,loss]
  ring

theorem cell {b d : ℝ} (hb : 0<b) (hd : 0<d) (j : ℕ) {n : ℕ} (hn : 0<n) :
    let I := ∫ u in multiplier d (n+1)..multiplier d n,integrand j (b/d) u
    I≤ step (j+1) d n*(n:ℝ)^(-b) ∧ step (j+1) d n*(n:ℝ)^(-b)≤2^b*I := by
  dsimp only
  let l := multiplier d (n+1)
  let r := multiplier d n
  have lr : l≤r := sub_nonneg.mp (dec_nn hd.le hn)
  have lpos : 0≤l := by dsimp [l,multiplier];positivity
  have r1 : r≤1 := ThetaHardyEndpointBlocks.bound hd.le hn
  have ap := div_pos hb hd
  have cont := continuous_kernel j ap
  let g (u : ℝ) := density j u*(n:ℝ)^(-b)
  have cg : Continuous g := (density_cont j).mul_const _
  have cost : step (j+1) d n*(n:ℝ)^(-b)=∫ u in l..r,g u := by
    rw [step_mass,intervalIntegral.integral_mul_const]
  rw [cost,←intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on lr (cont.intervalIntegrable ..) (cg.intervalIntegrable ..)
    intro u hu
    have pos : 0≤density j u := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hu.2.trans r1)) j)
    apply mul_le_mul_of_nonneg_left _ pos
    rw [←change_power hd hn]
    exact rpow_le_rpow (lpos.trans hu.1) hu.2 ap.le
  · apply intervalIntegral.integral_mono_on lr (cg.intervalIntegrable ..) ((cont.const_mul (2^b)).intervalIntegrable ..)
    intro u hu
    have pos : 0≤density j u := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (hu.2.trans r1)) j)
    have h := rpow_le_rpow lpos hu.1 ap.le
    change multiplier d (n+1)^(b/d)≤u^(b/d) at h
    rw [change_power hd (Nat.succ_pos n)] at h
    have q := (adjacent hb hn).trans (mul_le_mul_of_nonneg_left h (rpow_nonneg (by norm_num : (0:ℝ)≤2) b))
    exact (mul_le_mul_of_nonneg_left q pos).trans_eq (by unfold integrand;ring)

#print axioms adjacent
#print axioms step_mass
#print axioms cell
end Arxiv.«2501.03234».ThetaHardyBetaCells
