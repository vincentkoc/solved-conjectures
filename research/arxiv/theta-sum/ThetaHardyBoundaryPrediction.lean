import ThetaHardyRowPrediction
import ThetaHardyBoundaryLaw

/-! The primitive-row predictor disagrees on a vanishing fraction of the rows above t√p. -/
noncomputable section
open Filter Topology Real Finset
namespace Arxiv.«2501.03234».ThetaHardyBoundaryPrediction
open ThetaHardyHeightScale ThetaHardyRowPrediction ThetaHardyBoundaryErrors ThetaHardyBoundaryScales
open ThetaHardyExtremeCutoff ThetaHardyThresholdSandwich ThetaHardyMovingBudget ThetaHyperbolaDilation
open ThetaOddHyperbolaCount (scale)
open ThetaHardySquareRootCutoff (root)

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 4<t) :
    Tendsto (fun i => (disagreement (above (p i) (t*√(p i:ℝ))) (predicted (p i) (cap (p i) t)):ℝ)/
      (√(p i:ℝ)*log (p i:ℝ))) l (𝓝 0) := by
  let H i := cap (p i) t
  let e i := err (p i) (H i) 1
  let L i := inner (H i) (e i)
  let D i := root (p i)*log (p i:ℝ)
  have tp : 0<t := by linarith
  obtain ⟨G,r,S⟩ := caps P tp 0
  simp only [Nat.add_zero] at G r S
  obtain ⟨v,z⟩ := vanishing P G r 1
  have a := (ThetaHardyMovingBudget.ratios G v).1
  obtain ⟨lg,ls⟩ := dilation (by norm_num : (0:ℝ)<1) G a
  have Y := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp lg).mul (ls.mul S)
  have Q := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G).mul S
  have c : 2/π^2*((1/t)/2)=1/(π^2*t) := by ring
  rw [one_mul,c] at Y
  rw [c] at Q
  have lower : Tendsto (fun i => ((labels (L i)).card:ℝ)/D i) l (𝓝 (1/(π^2*t))) := by
    apply Y.congr'
    filter_upwards [lg.eventually_gt_atTop 0,G.eventually_gt_atTop 0] with i li hi
    change ((labels (L i)).card:ℝ)/scale (L i)*(scale (L i)/scale (H i)*(scale (H i)/D i))=_
    rw [div_mul_div_cancel₀ (scale_pos (show 0<H i from hi)).ne',div_mul_div_cancel₀ (scale_pos (show 0<L i from li)).ne']
  have main : Tendsto (fun i => ((labels (H i)).card:ℝ)/D i) l (𝓝 (1/(π^2*t))) := by
    apply Q.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    exact div_mul_div_cancel₀ (scale_pos hi).ne'
  have observed := ThetaHardySquareRootTails.original pr P ht
  have err0 : Tendsto (fun i => (4:ℝ)*H i*width (H i)/D i) l (𝓝 0) := by
    have b := ((z.const_mul 2).mul S)
    rw [mul_zero,zero_mul] at b
    apply b.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    simp only [Nat.cast_one]
    change 2*(2*(1:ℝ)*H i*width (H i)/scale (H i))*(scale (H i)/D i)=_
    rw [mul_assoc,div_mul_div_cancel₀ (scale_pos (show 0<H i from hi)).ne']
    ring
  have lim := (((observed.add main).add err0).sub (lower.const_mul 2))
  have val : 1/(π^2*t)+1/(π^2*t)+0-2*(1/(π^2*t))=0 := by ring
  rw [val] at lim
  apply squeeze_zero' _ _ lim
  · filter_upwards [P.eventually_gt_atTop 1] with i pi
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (log_nonneg (by exact_mod_cast pi.le)))
  · have m : 1/t<1/2 := (div_lt_div_iff₀ tp (by norm_num : (0:ℝ)<2)).mpr (by linarith)
    filter_upwards [pr,G.eventually_gt_atTop 0,lg.eventually_gt_atTop 0,(slow.1.comp G).eventually_gt_atTop 0,
      v.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),r.eventually (gt_mem_nhds m),P.eventually_gt_atTop 1]
      with i pi hi li k small rat p1
    let : Fact (p i).Prime := ⟨pi.1⟩
    have spp : (0:ℝ)<(p i).sqrt := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr pi.1.pos)
    change (H i:ℝ)/(p i).sqrt<1/2 at rat
    rw [div_lt_iff₀ spp] at rat
    have sm : 2*H i≤(p i).sqrt := by exact_mod_cast (show (2:ℝ)*H i≤(p i).sqrt by linarith only [rat])
    have rt : 0<root (p i) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr pi.1.pos)
    have eq : root (p i)*root (p i)=(p i:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h : (H i:ℝ)≤root (p i)/t := Nat.floor_le (div_nonneg rt.le tp.le)
    rw [le_div_iff₀ tp] at h
    have cmp : t*root (p i)≤(p i:ℝ)/H i := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hi)]
      nlinarith only [mul_le_mul_of_nonneg_right h rt.le,eq]
    have f := ThetaHardyRowPrediction.finite pi.2 hi sm cmp k small li
    let N := above (p i) (t*root (p i))
    let M := predicted (p i) (H i)
    have g : (disagreement N M:ℝ)+2*(labels (L i)).card≤N.card+(labels (H i)).card+4*(H i:ℝ)*width (H i) := by
      exact_mod_cast f
    change (disagreement N M:ℝ)/D i≤(N.card/D i+(labels (H i)).card/D i+4*(H i:ℝ)*width (H i)/D i)-
      2*(((labels (L i)).card:ℝ)/D i)
    rw [←mul_div_assoc,←add_div,←add_div,←sub_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg rt.le (log_nonneg (show (1:ℝ)≤p i by exact_mod_cast p1.le)))
    linarith only [g]

#print axioms original
end Arxiv.«2501.03234».ThetaHardyBoundaryPrediction
