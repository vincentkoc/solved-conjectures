import ThetaHardyCoarseScale
import ThetaHardySquareRootTails

/-! Exact absolute mass at a fixed square-root threshold for every odd prime denominator. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardySquareRootMass
open ThetaHardyLargeRowMass ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff
open ThetaHardyHeightScale ThetaHardyTotalLabelWeight
open ThetaHardySquareRootCutoff (root window)

lemma lower_height {ι : Type*} {l : Filter ι} {p : ι → ℕ} (P : Tendsto p l atTop) (t : ℝ) :
    ∀ᶠ i in l,t*root (p i)≤(p i:ℝ)/ThetaHardySquareRootCutoff.cutoff (p i) := by
  have R : Tendsto (fun i => root (p i)) l atTop := Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  filter_upwards [(tendsto_log_atTop.comp R).eventually_ge_atTop t,R.eventually_gt_atTop 1,
    (ThetaHardySquareRootCutoff.scales.1.comp P).eventually_gt_atTop 0] with i h ri ci
  have rt : 0<root (p i) := by linarith
  have L := Real.log_pos ri
  have k : (ThetaHardySquareRootCutoff.cutoff (p i):ℝ)≤root (p i)/log (root (p i)) := Nat.floor_le (div_nonneg rt.le L.le)
  have H := (le_div_iff₀ L).mp k
  have ck : 0<(ThetaHardySquareRootCutoff.cutoff (p i):ℝ) := Nat.cast_pos.mpr ci
  rw [le_div_iff₀ ck]
  have eq : root (p i)*root (p i)=(p i:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  change t ≤log (root (p i)) at h
  have c := mul_le_mul_of_nonneg_left h ck.le
  have q := mul_le_mul_of_nonneg_right (c.trans H) rt.le
  linarith only [q,eq]

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 4<t) :
    Tendsto (fun i => subtotal (p i) (t*√(p i:ℝ))/(log (p i:ℝ))^2) l (𝓝 (1/(4*π^2))) := by
  obtain ⟨b,bb⟩ := exists_nat_gt (1/(t-4))
  have d : 0<t-4 := by linarith
  have bp : (0:ℝ)<b := (div_pos one_pos d).trans bb
  have C : 4+1/(b:ℝ)<t := by
    rw [add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ bp]
    nlinarith only [(div_lt_iff₀ d).mp bb]
  obtain ⟨rough,size,w,e⟩ := ThetaHardyCoarseScale.scales P b (Nat.cast_pos.mp bp)
  let B i := b*(p i).sqrt
  have upper := w.add e
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ThetaHardyFullVariations.threshold pr P) upper
  · filter_upwards [lower_height P t] with i cmp
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold magnitude;positivity)
    exact fun h hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,cmp.trans_lt (mem_filter.mp hh).2⟩
  · filter_upwards [pr,rough.eventually (gt_mem_nhds C),size.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with i pi coarse small
    let : Fact (p i).Prime := ⟨pi.1⟩
    have pp : 0<(p i:ℝ) := Nat.cast_pos.mpr pi.1.pos
    have rt : 0<root (p i) := Real.sqrt_pos.mpr pp
    change (B i:ℝ)/p i<1 at small
    rw [div_lt_iff₀ pp,one_mul] at small
    have eq : root (p i)*root (p i)=(p i:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    change (cost (p i):ℝ)/root (p i)+root (p i)/(B i+1:ℕ)<t at coarse
    have c := mul_lt_mul_of_pos_right coarse rt
    rw [add_mul,div_mul_cancel₀ _ rt.ne',div_mul_eq_mul_div,eq] at c
    have h := ThetaHardyCoarseMass.upper pi.2 (B:=B i) (by exact_mod_cast small) c.le
    change _ ≤ W (B i)/(log (p i:ℝ))^2+_/_
    rw [←add_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)

#print axioms lower_height
#print axioms original
end Arxiv.«2501.03234».ThetaHardySquareRootMass
