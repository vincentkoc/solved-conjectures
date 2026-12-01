import Green51SparseProjectionGrowth
import Green51BinaryMaskParityLimits

/-! # The optimal binary parity constants for prescribed omitted sets below the three-eighths exponent -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum Green33AllOddBinaryBases Green51MaskLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem even_masks {ε : ℝ} (pos : 0 < ε) :
    ∃ c : ℝ,Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧ ∀ δ : ℝ,0 < δ →
      ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n)),0 ∉ D →
        (D.card : ℝ) ≤ ((2 : ℝ)^(2*n))^(3/8-ε) →
        (∃ W : Finset (Cube (2*n)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
          |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  obtain ⟨c,lo,hi,conv⟩ := Green33BinaryBasisConstant.even_binary_constant
  refine ⟨c,lo,hi,fun δ tol => ?_⟩
  simpa only [Nat.add_zero] using sparse_coefficient 0 pos
    (by simpa only [Nat.add_zero] using conv) δ tol

theorem odd_masks {ε : ℝ} (pos : 0 < ε) (δ : ℝ) (tol : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+1)),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^(2*n+1))^(3/8-ε) →
      (∃ W : Finset (Cube (2*n+1)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
        |(rootSize D : ℝ)/(2 : ℝ)^(n+1)-1| < δ := by
  have base : Tendsto (fun n : ℕ =>
      (minimum (Cube (2*n+1)) false 1 : ℝ)/(2 : ℝ)^n) atTop (𝓝 2) := by
    have lim := odd_minimum_limit.mul_const (2 : ℝ)
    rw [one_mul] at lim
    apply lim.congr
    intro n
    dsimp [oddMinimum]
    rw [pow_succ]
    field_simp
  filter_upwards [sparse_coefficient 1 pos base (2*δ) (by positivity)] with n hn
  intro D zero bd
  obtain ⟨w,s⟩ := hn D zero bd
  refine ⟨w,?_⟩
  rw [pow_succ,div_mul_eq_div_div,show (1 : ℝ)=2/2 by norm_num,←sub_div,abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end Green51SharedLines

#print axioms Green51SharedLines.even_masks
#print axioms Green51SharedLines.odd_masks
