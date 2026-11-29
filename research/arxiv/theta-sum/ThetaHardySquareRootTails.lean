import ThetaHardyBoundaryCounts
import ThetaHardyHeightScale

/-! At every fixed height t√p with t>4, the canonical even Hardy rows have the exact tail constant. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySquareRootTails
open ThetaHardyThresholdSandwich ThetaHardyHeightScale
open ThetaHardySquareRootCutoff (root)
open ThetaOddHyperbolaCount (scale)

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t : ℝ} (ht : 4<t) :
    Tendsto (fun i => ((above (p i) (t*√(p i:ℝ))).card:ℝ)/(√(p i:ℝ)*log (p i:ℝ))) l (𝓝 (1/(π^2*t))) := by
  have tp : 0<t := by linarith
  have small : 1/t<1/4 := by rw [div_lt_div_iff₀ tp (by norm_num : (0:ℝ)<4)];linarith
  have height (j : ℕ) :
      Tendsto (fun i => ((above (p i) ((p i:ℝ)/(cap (p i) t+j:ℕ))).card:ℝ)/(root (p i)*log (p i:ℝ))) l (𝓝 (1/(π^2*t))) := by
    obtain ⟨g,r,h⟩ := caps P tp j
    have z := (ThetaHardyBoundaryCounts.original pr P g small r).mul h
    have v : 2/π^2*((1/t)/2)=1/(π^2*t) := by ring
    rw [v] at z
    apply z.congr'
    filter_upwards [g.eventually_gt_atTop 0] with i hi
    exact div_mul_div_cancel₀ (ThetaHyperbolaDilation.scale_pos hi).ne'
  have low := height 0
  simp only [Nat.add_zero] at low
  have high := height 1
  have G := (caps P tp 0).1
  simp only [Nat.add_zero] at G
  have bounds : ∀ᶠ i in l,above (p i) ((p i:ℝ)/cap (p i) t) ⊆ above (p i) (t*√(p i:ℝ)) ∧
      above (p i) (t*√(p i:ℝ)) ⊆ above (p i) ((p i:ℝ)/(cap (p i) t+1:ℕ)) := by
    filter_upwards [G.eventually_gt_atTop 0,P.eventually_gt_atTop 0] with i hi pi
    have r : 0<root (p i) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr pi)
    have eq : root (p i)*root (p i)=(p i:ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have a : (cap (p i) t:ℝ)≤root (p i)/t := Nat.floor_le (div_nonneg r.le tp.le)
    have b : root (p i)/t<(cap (p i) t:ℝ)+1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ tp] at a
    rw [div_lt_iff₀ tp] at b
    have x : t*root (p i)≤(p i:ℝ)/cap (p i) t := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hi)]
      nlinarith only [mul_le_mul_of_nonneg_left a r.le,eq]
    have y : (p i:ℝ)/(cap (p i) t+1:ℕ)≤t*root (p i) := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left b.le r.le,eq]
    exact ⟨fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,x.trans_lt (mem_filter.mp hh).2⟩,
      fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,y.trans_lt (mem_filter.mp hh).2⟩⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [bounds,P.eventually_gt_atTop 1] with i h pi
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h.1) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (show (1:ℝ)≤p i by exact_mod_cast pi.le)))
  · filter_upwards [bounds,P.eventually_gt_atTop 1] with i h pi
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card h.2) (mul_nonneg (Real.sqrt_nonneg _)
      (Real.log_nonneg (show (1:ℝ)≤p i by exact_mod_cast pi.le)))

#print axioms original
end Arxiv.«2501.03234».ThetaHardySquareRootTails
