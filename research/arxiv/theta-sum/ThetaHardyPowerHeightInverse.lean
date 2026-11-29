import ThetaHardyPowerHeightWindow

/-! A signed inverse theorem for cutoffs between two consecutive reciprocal heights. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightInverse
open ThetaHardyThresholdSandwich ThetaHardyRowPrediction ThetaHardyThresholdWindows ThetaHardyExtremeCutoff
open ThetaOddHyperbolaCount (scale)
open ThetaHyperbolaDilation

variable {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {y : ι → ℝ}
theorem original (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (G : Tendsto H l atTop)
    (tiny : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 0))
    (threshold : ∀ᶠ i in l,(p i:ℝ)/(H i+1:ℕ)≤y i ∧ y i≤(p i:ℝ)/H i) :
    Tendsto (fun i => (disagreement (above (p i) (y i)) (predicted (p i) (H i)):ℝ)/scale (H i)) l (𝓝 0) := by
  let J i := H i+1
  let L i := innerCap (p i) (H i)
  let k := 2/π^2
  have pr' := pr.mono (fun _ h => h.1)
  have GG := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp G
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop GG
  have rat : Tendsto (fun i => (J i:ℝ)/H i) l (𝓝 1) := by
    have v := z.const_add 1
    rw [add_zero] at v
    apply v.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    change 1+1/(H i:ℝ)=((H i+1:ℕ):ℝ)/H i
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hi.ne']
  have jsmall : Tendsto (fun i => (J i:ℝ)/(p i).sqrt) l (𝓝 0) := by
    have z := rat.mul tiny
    rw [mul_zero] at z
    apply z.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    field_simp [Nat.cast_ne_zero.mpr hi.ne']
  obtain ⟨jg,js⟩ := dilation (by norm_num : (0:ℝ)<1) G rat
  have a := (ratios G pr' tiny).1
  obtain ⟨lg,ls⟩ := dilation (by norm_num : (0:ℝ)<1) G a
  have normalized {f : ι → ℝ} {U : ι → ℕ} (UG : Tendsto U l atTop)
      (src : Tendsto (fun i => f i/scale (U i)) l (𝓝 k))
      (ratio : Tendsto (fun i => scale (U i)/scale (H i)) l (𝓝 1)) : Tendsto (fun i => f i/scale (H i)) l (𝓝 k) := by
    have h := src.mul ratio
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [UG.eventually_gt_atTop 0] with i ui
    field_simp [(scale_pos ui).ne']
  have actual := normalized jg (ThetaHardyMesoscopicCounts.original pr jg jsmall) js
  have pred := ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G
  have core := normalized lg (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp lg) ls
  have bound := (actual.add pred).sub (core.const_mul 2)
  change Tendsto _ l (𝓝 (k+k-2*k)) at bound
  rw [show k+k-2*k=0 by ring] at bound
  apply squeeze_zero' ((G.eventually_gt_atTop 0).mono (fun _ hi => div_nonneg (Nat.cast_nonneg _) (scale_pos hi).le)) _ bound
  filter_upwards [pr,G.eventually_gt_atTop 0,lg.eventually_gt_atTop 0,threshold,
    tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),(small_error pr' tiny).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with i pi hi li th small err
  let : Fact (p i).Prime := ⟨pi.1⟩
  have r := (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos) : (0:ℝ)<(p i).sqrt)).mp small
  have sz : (2:ℝ)*H i≤(p i).sqrt := by linarith
  have v := ThetaHardyPowerHeightWindow.shared_window pi.2 hi (by exact_mod_cast sz) err li th.1 th.2
  have w : (disagreement (above (p i) (y i)) (predicted (p i) (H i)):ℝ)+2*(labels (L i)).card≤
      (above (p i) ((p i:ℝ)/J i)).card+(labels (H i)).card := by exact_mod_cast v
  change _≤_/_+_/_-2*(_/_)
  rw [←mul_div_assoc,←add_div,←sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [w]) (scale_pos hi).le

end Arxiv.«2501.03234».ThetaHardyPowerHeightInverse
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightInverse.original
