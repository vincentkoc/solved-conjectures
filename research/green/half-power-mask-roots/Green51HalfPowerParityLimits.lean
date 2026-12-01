import Green51ThinRootUniformLimits
import Green51BinaryMaskParityLimits
import Green51BinaryRootCountingBarrier

/-! # Optimal even and odd roots with prescribed omitted sums -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum Green33AllOddBinaryBases Green51MaskLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem even_logarithmic :
    ∃ c : ℝ,Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧ ∀ δ : ℝ,0 < δ →
      ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n)),0 ∉ D →
        K*(n+1)^4*D.card ≤ 2^n →
        (∃ W : Finset (Cube (2*n)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
          |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  obtain ⟨c,lo,hi,conv⟩ := Green33BinaryBasisConstant.even_binary_constant
  refine ⟨c,lo,hi,fun δ tol => ?_⟩
  simpa only [Nat.add_zero] using fourth_power_coefficient 0
    (by simpa only [Nat.add_zero] using conv) δ tol

theorem odd_logarithmic (δ : ℝ) (tol : 0 < δ) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+1)),0 ∉ D →
      K*(n+1)^4*D.card ≤ 2^n →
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
  obtain ⟨K,kp,all⟩ := fourth_power_coefficient 1 base (2*δ) (by positivity)
  refine ⟨K,kp,?_⟩
  filter_upwards [all] with n hn
  intro D zero bd
  obtain ⟨w,s⟩ := hn D zero bd
  refine ⟨w,?_⟩
  rw [pow_succ,div_mul_eq_div_div,show (1 : ℝ)=2/2 by norm_num,←sub_div,abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem power_room (j K : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ d : ℕ, (d : ℝ) ≤ ((2 : ℝ)^(2*n+j))^(1/2-ε) →
      K*(n+1)^4*d ≤ 2^n := by
  obtain ⟨M,large⟩ := exists_nat_gt ((j : ℝ)/ε)
  filter_upwards [polynomial_slack K 4 pos,eventually_ge_atTop M] with n slack late
  intro d bd
  have offset : (j : ℝ) ≤ ε*n := ((div_lt_iff₀ pos).mp large).le.trans
    (by simpa only [mul_comm ε] using mul_le_mul_of_nonneg_right (by exact_mod_cast late : (M : ℝ) ≤ n) pos.le)
  have exp : ε*n+((2*n+j : ℕ) : ℝ)*(1/2-ε) ≤ n := by
    push_cast
    nlinarith only [offset,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pos.le,Nat.cast_nonneg (α := ℝ) j]
  have label : ((2 : ℝ)^(2*n+j))^(1/2-ε)=(2 : ℝ)^(((2*n+j : ℕ) : ℝ)*(1/2-ε)) := by
    rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
  rw [label] at bd
  have bound := mul_le_mul slack bd (Nat.cast_nonneg d) (Real.rpow_pos_of_pos (by norm_num) _).le
  rw [←Real.rpow_add (by norm_num)] at bound
  have cmp := bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) exp)
  rw [Real.rpow_natCast] at cmp
  exact_mod_cast cmp

theorem even_power {ε : ℝ} (pos : 0 < ε) :
    ∃ c : ℝ,Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧ ∀ δ : ℝ,0 < δ →
      ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n)),0 ∉ D →
        (D.card : ℝ) ≤ ((2 : ℝ)^(2*n))^(1/2-ε) →
        (∃ W : Finset (Cube (2*n)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
          |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  obtain ⟨c,lo,hi,all⟩ := even_logarithmic
  refine ⟨c,lo,hi,fun δ dp => ?_⟩
  obtain ⟨K,kp,h⟩ := all δ dp
  filter_upwards [h,power_room 0 K pos] with n hn room
  intro D zero bd
  exact hn D zero (room _ (by simpa only [Nat.add_zero] using bd))

theorem odd_power {ε : ℝ} (pos : 0 < ε) (δ : ℝ) (tol : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+1)),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^(2*n+1))^(1/2-ε) →
      (∃ W : Finset (Cube (2*n+1)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
        |(rootSize D : ℝ)/(2 : ℝ)^(n+1)-1| < δ := by
  obtain ⟨K,kp,h⟩ := odd_logarithmic δ tol
  filter_upwards [h,power_room 1 K pos] with n hn room
  intro D zero bd
  exact hn D zero (room _ bd)

end Green51SharedLines

#print axioms Green51SharedLines.even_logarithmic
#print axioms Green51SharedLines.odd_logarithmic
#print axioms Green51SharedLines.power_room
#print axioms Green51SharedLines.even_power
#print axioms Green51SharedLines.odd_power
