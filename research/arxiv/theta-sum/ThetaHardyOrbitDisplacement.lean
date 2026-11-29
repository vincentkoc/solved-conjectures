import ThetaHardyUniformCorrelation

/-! Every translation in a moving prime coordinate has uniformly small effect
at the same scale as the positive conditional covariance. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyOrbitDisplacement
open ThetaHardyFlipTerms ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerTail
open ThetaHardyTranslatedRows ThetaHardyFlipSeparation ThetaHardyPrimeOrbitRows ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum ThetaHardyPowerPeriods

def budget (d : ℝ) := 2+2*∑' z,weight z^(1+d)
lemma two_le (d : ℝ) : 2 ≤ budget d := by
  have H : 0 ≤ ∑' z,weight z^(1+d) := tsum_nonneg (fun z => rpow_nonneg (weight_nonneg z) (1+d))
  unfold budget
  linarith

theorem oscillation {p : ℕ} (hp : p.Prime) {d : ℝ} (hd : 0<d) (x : G) (v : (ZMod p)ˣ) :
    |mark d (shift hp v*x)-mark d x| ≤ budget d*scale p d := by
  let y := shift hp v*x
  let diff (z : ℕ×ℕ) := term d z y-term d z x
  have hs : Summable diff := (summable_term hd y).sub (summable_term hd x)
  have eq : mark d y-mark d x=∑' z,diff (stretch p z) := by
    rw [mark,mark,← (summable_term hd _).tsum_sub (summable_term hd _)]
    apply ((inject hp).tsum_eq _).symm
    rintro ⟨u,b⟩ h
    by_cases hb : p∣b
    · obtain ⟨c,rfl⟩ := hb
      exact ⟨(u,c),rfl⟩
    · let : NeZero b := ⟨fun H => hb (H ▸ dvd_zero p)⟩
      exfalso
      apply h
      simp [term,y,fixed_row hp hb]
  have M (z : ℕ×ℕ) : ‖diff (stretch p z)‖ ≤ (2*scale p d)*weight z^(1+d) := by
    have l := majorant d (stretch p z) y
    have r := majorant d (stretch p z) x
    rw [factor] at l r
    exact (norm_sub_le ..).trans ((add_le_add l r).trans_eq (by ring))
  have hb := (summable_weights hd).mul_left (2*scale p d)
  have H := (norm_tsum_le_tsum_norm (hs.comp_injective (inject hp)).norm).trans
    ((hs.comp_injective (inject hp)).norm.tsum_le_tsum M hb)
  rw [Real.norm_eq_abs,tsum_mul_left] at H
  simp only [Function.comp_apply] at H
  change |mark d y-mark d x|≤_
  rw [eq]
  unfold budget
  nlinarith only [H,scale_pos hp d]

#print axioms oscillation
end Arxiv.«2501.03234».ThetaHardyOrbitDisplacement
