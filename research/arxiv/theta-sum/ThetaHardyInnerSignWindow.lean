import ThetaHardyModelScales
import ThetaHardySignedTailMass

/-! A fixed inner square-root cutoff already carries the full leading reciprocal mass of the outer threshold. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyInnerSignWindow
open ThetaHardyHeightScale ThetaHardyExtremeCutoff ThetaHardySignedLabelWeight
open ThetaHardySignedTailMass ThetaHardyAbsoluteTailMass ThetaPrimitiveLayerMass

theorem inside {p : ℕ} [Fact p.Prime] (odd : p%2=1) {t : ℝ} (ht : 4<t)
    (H : ℕ) (eq : H=cap p (t+8)) (positive : 0<H) (neg : Bool) :
    mass (indicator p neg) H-allowance p H≤part p (t*√(p:ℝ)) neg := by
  have pp := (Fact.out : p.Prime).pos
  have rt := sqrt_pos.mpr (Nat.cast_pos.mpr pp : 0<(p:ℝ))
  have h : 0<t+8 := by linarith
  have v : (H:ℝ)≤√(p:ℝ)/(t+8) := by
    rw [eq];exact Nat.floor_le (div_nonneg rt.le h.le)
  have e := (le_div_iff₀ h).mp v
  have Hpos : 0<(H:ℝ) := Nat.cast_pos.mpr positive
  have z : 2*(H:ℝ)<√(p:ℝ) := by nlinarith only [e,mul_pos Hpos (show 0<t+8-2 by linarith)]
  have sq := pow_lt_pow_left₀ z (show 0≤2*(H:ℝ) by positivity) (by decide : 2≠0)
  rw [sq_sqrt (Nat.cast_nonneg p)] at sq
  have q : 2*H^2<p := by exact_mod_cast (show 2*(H:ℝ)^2<p by nlinarith only [sq,sq_nonneg (H:ℝ)])
  have le : H≤p.sqrt := by
    apply Nat.le_sqrt.mpr
    nlinarith only [q,Nat.zero_le (H^2),pow_two H]
  apply compare odd le q neg
  have fl : (p.sqrt:ℝ)≤√(p:ℝ) := by
    rw [←nat_floor_real_sqrt_eq_nat_sqrt];exact Nat.floor_le rt.le
  have co : (cost p:ℝ)≤4*√(p:ℝ)+2 := by unfold cost;push_cast;linarith
  have r1 : 1≤√(p:ℝ) := (le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by simpa using (show (1:ℝ)≤p by exact_mod_cast pp))
  have budget := mul_le_mul_of_nonneg_right e rt.le
  have more := mul_lt_mul_of_pos_right (show t*√(p:ℝ)+(cost p:ℝ)<(t+8)*√(p:ℝ) by linarith only [co,r1]) Hpos
  rw [lt_div_iff₀ Hpos]
  nlinarith only [budget,more,sq_sqrt (Nat.cast_nonneg p)]

end Arxiv.«2501.03234».ThetaHardyInnerSignWindow
#print axioms Arxiv.«2501.03234».ThetaHardyInnerSignWindow.inside
