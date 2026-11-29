import ThetaConductorProductCertificate
import Mathlib.Analysis.Real.Pi.Bounds

/-! A kernel-computed outward-rounded enclosure of the prime-conductor variance constant. -/
namespace Arxiv.«2501.03234».ThetaPrimeProductNumerical
open Finset Real ThetaConductorProductCertificate ThetaProductEnclosure ThetaPrimeConductorProduct
open ThetaConductorFactorProduct ThetaFinitePhaseApproximation
noncomputable section

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem certificate : interval 100000000 8193 = (336751327,336752355) := by decide +kernel

theorem original : 2729/1000 < constant ∧ constant < 2734/1000 := by
  let s := cutoff 8193
  have contains (t : OddPrime) (h : t.val≤8192) : t∈s := by
    apply Finset.mem_subtype.mpr
    exact mem_range.mpr (by omega)
  have ⟨L,U⟩ := rational (by decide : 12<8192) s contains
  have e := encloses 100000000 8193
  rw [certificate] at e
  change (336751327:ℝ)≤100000000*blockEnergy s ∧ 100000000*blockEnergy s≤336752355 at e
  have pp := Real.pi_pos
  have lπ := Real.pi_gt_d4
  have uπ := Real.pi_lt_d4
  have low : (2729/1000:ℝ)<8/π^2*blockEnergy s := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    nlinarith only [e.1,mul_self_lt_mul_self pp.le uπ]
  have high : (8/π^2*blockEnergy s)*(8192/(8192-12):ℝ)<2734/1000 := by
    rw [div_mul_eq_mul_div]
    have hp : 0<π^2 := by positivity
    field_simp
    nlinarith only [e.2,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤3.1415) lπ]
  exact ⟨low.trans_le L,U.trans_lt high⟩

#print axioms certificate
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeProductNumerical
