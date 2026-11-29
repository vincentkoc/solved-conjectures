import ThetaHardyFullVariations
import ThetaHardyBoundaryErrors

/-! The coarse primitive hyperbola still bounds the absolute mass without any injectivity hypothesis. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCoarseMass
open ThetaHardyLargeRowMass ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich
open ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass ThetaPrimitiveHardyInjection
open ThetaExtremeHardyLabels ThetaHardyFareyEstimate
open ThetaRationalRows (row)

theorem upper {p B : ℕ} [Fact p.Prime] (odd : p%2=1) (bp : B<p) {y : ℝ}
    (coarse : cost p+(p:ℝ)/(B+1:ℕ)≤y) :
    subtotal p y ≤ W B+((labels B).card:ℝ)*((4*B+2:ℝ)/p) := by
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply (outside odd coarse).trans
  unfold imageMass
  apply (sum_image_le_of_nonneg (fun h _ => show 0≤ magnitude p h by unfold magnitude;positivity)).trans
  have each : ∀ z∈labels B,magnitude p (rowIndex p z)≤1/(z.1*z.2:ℕ)+(4*B+2:ℝ)/p := by
    rintro ⟨u,b⟩ m
    obtain ⟨hu,hb,ou,ob,c,prod⟩ := spec.mp m
    have a := individual odd hu.1 hb.1 c (unit p u) (unit p b) (unit_coe hu.1 (hu.2.trans_lt bp)) (unit_coe hb.1 (hb.2.trans_lt bp))
    rw [if_pos ⟨ou,ob⟩] at a
    change |(row (slope p u b):ℝ)-(p:ℝ)/(u*b:ℕ)|≤2*((u:ℝ)+b)+2 at a
    have z := abs_sub_abs_le_abs_sub (row (slope p u b):ℝ) ((p:ℝ)/(u*b:ℕ))
    rw [abs_of_nonneg (by positivity : 0≤(p:ℝ)/(u*b:ℕ))] at z
    rw [magnitude,abs_value odd]
    change |(row (slope p u b):ℝ)|/p≤1/(u*b:ℕ)+(4*B+2:ℝ)/p
    have h1 : (u:ℝ)≤B := by exact_mod_cast hu.2
    have h2 : (b:ℝ)≤B := by exact_mod_cast hb.2
    rw [div_le_iff₀ pp,add_mul,div_mul_cancel₀ _ pp.ne',one_div,inv_mul_eq_div]
    linarith only [a,z,h1,h2]
  have s := sum_le_sum each
  simpa only [W,mass,sum_add_distrib,sum_const,nsmul_eq_mul] using s

#print axioms upper
end Arxiv.«2501.03234».ThetaHardyCoarseMass
