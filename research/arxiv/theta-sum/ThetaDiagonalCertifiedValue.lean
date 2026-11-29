import ThetaDiagonalRationalEnclosure
import ThetaDiagonalNumericalData

/-! A certified decimal enclosure for the constant term of the unnormalized diagonal. -/
namespace Arxiv.«2501.03234».ThetaDiagonalCertifiedValue
open Real Finset Filter ThetaDiagonalBernoulliTable ThetaDiagonalRationalCoefficients
open ThetaDiagonalRationalEnclosure ThetaDiagonalNumericalData ThetaDiagonalThirdTerm
open ThetaDivisibleDiagonal ThetaDiagonalConstant
noncomputable section

private theorem outer_eq {r : ℕ} (hr : r<10) : outer r=tabOuter r := by
  simp only [outer,tabOuter,tab_eq hr]

private theorem odd_eq {r : ℕ} (hr : r<10) : odd r=tabOdd r := by
  simp only [odd,tabOdd,tab_eq hr]

private theorem pos_eq (x : ℚ) : posQ 10 x=pos x := by
  apply sum_congr rfl;intro r hr
  simp only [main,outer_eq (mem_range.mp hr),odd_eq (mem_range.mp hr)]

private theorem neg_eq (x : ℚ) : negQ 10 x=neg x := by
  apply sum_congr rfl;intro r hr;apply sum_congr rfl;intro s hs
  simp only [cross,outer_eq (mem_range.mp hr),odd_eq (mem_range.mp hr),outer_eq (mem_range.mp hs)]

theorem bounds : (0.2940766:ℝ)< -nextConstant ∧ -nextConstant<(0.2940777:ℝ) := by
  have hl : (lo:ℝ)≤π := by norm_num [lo];linarith only [pi_gt_d20]
  have hh : π≤(hi:ℝ) := by norm_num [hi];linarith only [pi_lt_d20]
  have H := endpoints 10 (by norm_num [lo]) hl hh
  rw [pos_eq,pos_eq,neg_eq,neg_eq] at H
  have hL : ((0.2940766:ℚ):ℝ)<((pos lo-neg hi-tail:ℚ):ℝ) := by
    exact_mod_cast ThetaDiagonalNumericalData.bounds.1
  have hU : ((pos hi-neg lo+tail:ℚ):ℝ)<((0.2940777:ℚ):ℝ) := by
    exact_mod_cast ThetaDiagonalNumericalData.bounds.2
  exact ⟨by simpa using hL.trans_le H.1,by simpa using H.2.trans_lt hU⟩

theorem eventual : ∀ᶠ n : ℕ in atTop,
    0.2940766<(n:ℝ)*log n/2+diagonalConstant*n-divisibleDiagonal n ∧
    (n:ℝ)*log n/2+diagonalConstant*n-divisibleDiagonal n<0.2940777 := by
  have hl := ThetaDiagonalThirdTerm.original.eventually_lt_const (show nextConstant< -0.2940766 by linarith only [bounds.1])
  have hh := ThetaDiagonalThirdTerm.original.eventually_const_lt (show -0.2940777<nextConstant by linarith only [bounds.2])
  filter_upwards [hl,hh] with n h₁ h₂
  change divisibleDiagonal n-n*log (n:ℝ)/2-diagonalConstant*n< -0.2940766 at h₁
  change -0.2940777<divisibleDiagonal n-n*log (n:ℝ)/2-diagonalConstant*n at h₂
  constructor <;> linarith

#print axioms bounds
#print axioms eventual
end
end Arxiv.«2501.03234».ThetaDiagonalCertifiedValue
