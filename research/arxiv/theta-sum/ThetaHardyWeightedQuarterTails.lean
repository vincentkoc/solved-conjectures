import ThetaHardyWeightedShareTransfer

/-! Both signed portions of the first absolute moment occupy at least one quarter of the mass. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyWeightedQuarterTails
open ThetaHardyThresholdWindows ThetaHardyExtremeCutoff ThetaHardySignedLabelWeight
open ThetaHardyTotalLabelWeight ThetaHardySignedTailMass ThetaHardyLargeRowMass
open ThetaHyperbolaDilation

theorem original {ι : Type*} {l : Filter ι} {p H : ι → ℕ}
    (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (hH : Tendsto H l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in l,∀ neg : Bool,1/4-ε< share (p i) (H i) neg ∧ share (p i) (H i) neg<3/4+ε := by
  have pr := hp.mono fun _ hi => hi.1
  have lr := (ratios hH pr h).1
  have lg := (dilation (by norm_num : (0:ℝ)<1) hH lr).1
  have E := (small_error pr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have K := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have each (neg : Bool) : ∀ᶠ i in l,1/4-ε< share (p i) (H i) neg := by
    apply ThetaHardyWeightedShareTransfer.lower hp hH h lr 1 neg _ hε
    filter_upwards [hp,hH.eventually_gt_atTop 0,lg.eventually_gt_atTop 0,E,K] with i pi hi li e k
    let : Fact (p i).Prime := ⟨pi.1⟩
    have ps : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
    have t := (div_lt_iff₀ ps).mp k
    have small : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [t])
    obtain ⟨sl,sc,x,_⟩ := ThetaHardyMesoscopicCounts.cap_spec hi small e li
    have err : 0≤error (p i) (H i) := by unfold error;positivity
    have hl : (innerCap (p i) (H i):ℝ)≤H i/(1+2*error (p i) (H i)) := Nat.floor_le (by positivity)
    have cap : innerCap (p i) (H i)≤H i := by
      exact_mod_cast hl.trans (div_le_self (Nat.cast_nonneg _) (by linarith))
    refine ⟨cap,sl,sc,x,?_⟩
    simpa only [one_mul] using universal pi.1 (sl.trans_lt (Nat.sqrt_lt_self pi.1.one_lt)) li neg
  have T := ThetaHardyAbsoluteTailMass.original hp hH h
  have nz := T.eventually (lt_mem_nhds (by positivity : (0:ℝ)<1/π^2))
  filter_upwards [each true,each false,nz,hH.eventually_gt_atTop 0] with i a b z hi neg
  have pos := (div_pos_iff_of_pos_right (pow_pos (log_pos hi) 2)).mp z
  have sum : share (p i) (H i) false+share (p i) (H i) true=1 := by
    unfold share
    rw [←add_div,show true=(!false) by decide,both _ (by positivity),div_self pos.ne']
  cases neg <;> constructor <;> linarith only [a,b,sum]

#print axioms original
end Arxiv.«2501.03234».ThetaHardyWeightedQuarterTails
