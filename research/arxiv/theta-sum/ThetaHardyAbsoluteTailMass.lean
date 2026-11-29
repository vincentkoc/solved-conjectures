import ThetaHardyLargeRowMass
import ThetaHardyMesoscopicCounts

/-! The original absolute large-row subtotal has exact leading coefficient one over pi squared. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyAbsoluteTailMass
open ThetaHardyTotalLabelWeight ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich
open ThetaHardyThresholdWindows ThetaHardyLargeRowMass ThetaHyperbolaDilation
open ThetaOddHyperbolaCount (scale)

def allowance (p V : ℕ) : ℝ := (labels V).card*((cost p:ℝ)/p)

variable {ι : Type*} {l : Filter ι} {p H V : ι → ℕ}

lemma models (hp : ∀ᶠ i in l,(p i).Prime) (hH : Tendsto H l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    (v : Tendsto (fun i => (V i:ℝ)/H i) l (𝓝 1)) :
    Tendsto (fun i => W (V i)/logScale (H i)^2) l (𝓝 (1/π^2)) ∧
    Tendsto (fun i => allowance (p i) (V i)/logScale (H i)^2) l (𝓝 0) ∧
    ∀ᶠ i in l,2*V i≤(p i).sqrt := by
  obtain ⟨vg,vs⟩ := dilation (by norm_num : (0:ℝ)<1) hH v
  have r : Tendsto (fun i => logScale (V i)/logScale (H i)) l (𝓝 1) := by
    have q := vs.div v (by norm_num : (1:ℝ)≠0)
    rw [div_one] at q
    apply q.congr'
    filter_upwards [vg.eventually_gt_atTop 0,hH.eventually_gt_atTop 0] with i vi hi
    change ((V i:ℝ)*logScale (V i)/((H i:ℝ)*logScale (H i)))/((V i:ℝ)/H i)=_
    field_simp [Nat.cast_ne_zero.mpr vi.ne',Nat.cast_ne_zero.mpr hi.ne',(log_pos hi).ne']
  have M := (ThetaHardyTotalLabelWeight.original.comp vg).mul (r.pow 2)
  rw [one_pow,mul_one] at M
  have N := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp vg).mul vs
  rw [mul_one] at N
  have E := (N.mul (small_error hp h)).div_atTop (log_top.comp hH)
  refine ⟨M.congr' ?_,E.congr' ?_,?_⟩
  · filter_upwards [vg.eventually_gt_atTop 0] with i vi
    change W (V i)/logScale (V i)^2*(logScale (V i)/logScale (H i))^2=_
    rw [div_pow]
    field_simp [(log_pos vi).ne']
  · filter_upwards [vg.eventually_gt_atTop 0,hH.eventually_gt_atTop 0] with i vi hi
    dsimp only [Function.comp_apply,allowance,error]
    change ((_:ℝ)/scale (V i)*(scale (V i)/scale (H i))*_)/logScale (H i)=_
    rw [div_mul_div_cancel₀ (scale_pos vi).ne']
    change ((_:ℝ)/((H i:ℝ)*logScale (H i))*((cost (p i):ℝ)*H i/p i))/logScale (H i)=_
    field_simp [Nat.cast_ne_zero.mpr hi.ne',(log_pos hi).ne']
  · have a := v.mul h
    rw [mul_zero] at a
    filter_upwards [hH.eventually_gt_atTop 0,hp,a.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi pi sm
    have ps : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.pos)
    change (V i:ℝ)/H i*((H i:ℝ)/(p i).sqrt)<1/2 at sm
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hi.ne'),div_lt_iff₀ ps] at sm
    exact_mod_cast (show (2:ℝ)*V i≤(p i).sqrt by linarith only [sm])

theorem original (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (hH : Tendsto H l atTop)
    (h : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0)) :
    Tendsto (fun i => subtotal (p i) ((p i:ℝ)/H i)/logScale (H i)^2) l (𝓝 (1/π^2)) := by
  have pr := hp.mono fun _ hi => hi.1
  obtain ⟨lr,ur⟩ := ratios hH pr h
  obtain ⟨L,EL,lcap⟩ := models pr hH h lr
  obtain ⟨U,EU,ucap⟩ := models pr hH h ur
  have low := L.sub EL
  have upp := U.add EU
  rw [sub_zero] at low
  rw [add_zero] at upp
  have ⟨lg,_⟩ := dilation (by norm_num : (0:ℝ)<1) hH lr
  have Z := (small_error pr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have K := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have bounds : ∀ᶠ i in l,
      W (innerCap (p i) (H i))-allowance (p i) (innerCap (p i) (H i))≤ subtotal (p i) ((p i:ℝ)/H i) ∧
      subtotal (p i) ((p i:ℝ)/H i)≤W (outerCap (p i) (H i))+allowance (p i) (outerCap (p i) (H i)) := by
    filter_upwards [hp,hH.eventually_gt_atTop 0,lg.eventually_gt_atTop 0,ucap,Z,K] with i pi hi li uc z k
    let : Fact (p i).Prime := ⟨pi.1⟩
    have ps : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
    have t := (div_lt_iff₀ ps).mp k
    have sm : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [t])
    obtain ⟨sl,cap,x,y⟩ := ThetaHardyMesoscopicCounts.cap_spec hi sm z li
    have sc : 2*(outerCap (p i) (H i))^2<p i := by
      have a := Nat.mul_self_le_mul_self uc
      have b := Nat.sqrt_le (p i)
      have g := pi.1.pos
      nlinarith only [a,b,g]
    have lo := abs_le.mp (approximation pi.2 sl cap)
    have up := abs_le.mp (approximation pi.2 (by omega) sc)
    unfold allowance
    exact ⟨(by linarith only [lo.1] : _≤ imageMass _ _).trans (inside pi.2 sl x),
      (outside pi.2 y).trans (by linarith only [up.2])⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low upp
  · filter_upwards [bounds] with i bi
    rw [←sub_div]
    exact div_le_div_of_nonneg_right bi.1 (sq_nonneg _)
  · filter_upwards [bounds] with i bi
    rw [←add_div]
    exact div_le_div_of_nonneg_right bi.2 (sq_nonneg _)

#print axioms models
#print axioms original
end Arxiv.«2501.03234».ThetaHardyAbsoluteTailMass
