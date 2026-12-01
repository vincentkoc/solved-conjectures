import Green51TwoLogarithmMaskCoefficients
import Green51BinaryMaskParityLimits

/-! # Uniform bounds for even and odd dimension with exact sumset complements -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum Green33AllOddBinaryBases Green51MaskLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem even_quadratic :
    ∃ c : ℝ,Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧ ∀ δ : ℝ,0 < δ →
      ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n)),0 ∉ D →
        K*(n+1)^2*D.card ≤ 2^n →
        (∃ W : Finset (Cube (2*n)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
          |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  obtain ⟨c,lo,hi,conv⟩ := Green33BinaryBasisConstant.even_binary_constant
  refine ⟨c,lo,hi,fun δ tol => ?_⟩
  simpa only [Nat.add_zero] using two_log_coefficient 0
    (by simpa only [Nat.add_zero] using conv) δ tol

theorem odd_quadratic (δ : ℝ) (tol : 0 < δ) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+1)),0 ∉ D →
      K*(n+1)^2*D.card ≤ 2^n →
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
  obtain ⟨K,kp,all⟩ := two_log_coefficient 1 base (2*δ) (by positivity)
  refine ⟨K,kp,?_⟩
  filter_upwards [all] with n hn
  intro D zero bd
  obtain ⟨w,s⟩ := hn D zero bd
  refine ⟨w,?_⟩
  rw [pow_succ,div_mul_eq_div_div,show (1 : ℝ)=2/2 by norm_num,←sub_div,abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith


theorem eventual_budget (d : ℕ → ℕ)
    (small : Tendsto (fun n : ℕ => (((n+1)^2*d n : ℕ) : ℝ)/(2 : ℝ)^n) atTop (𝓝 0))
    (K : ℕ) (kp : 0 < K) : ∀ᶠ n : ℕ in atTop,K*(n+1)^2*d n ≤ 2^n := by
  have kpos : 0 < (K : ℝ) := by exact_mod_cast kp
  filter_upwards [small.eventually_lt_const (one_div_pos.mpr kpos)] with n hn
  have upper := (div_lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^n) kpos).mp hn
  rw [one_mul] at upper
  have bound : ((K*(n+1)^2*d n : ℕ) : ℝ) ≤ (2 : ℝ)^n := by
    push_cast at upper ⊢
    nlinarith only [upper.le]
  exact_mod_cast bound

theorem even_scheduled :
    ∃ c : ℝ,Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧
      ∀ D : (n : ℕ) → Finset (Cube (2*n)), (∀ᶠ n : ℕ in atTop,0 ∉ D n) →
        Tendsto (fun n : ℕ => (((n+1)^2*(D n).card : ℕ) : ℝ)/(2 : ℝ)^n) atTop (𝓝 0) →
        (∀ᶠ n : ℕ in atTop,∃ W : Finset (Cube (2*n)),W+W=(D n)ᶜ ∧ W.card=rootSize (D n)) ∧
          Tendsto (fun n : ℕ => (rootSize (D n) : ℝ)/(2 : ℝ)^n) atTop (𝓝 c) := by
  obtain ⟨c,lo,hi,uniform⟩ := even_quadratic
  refine ⟨c,lo,hi,?_⟩
  intro D zero small
  have close (δ : ℝ) (pos : 0 < δ) : ∀ᶠ n : ℕ in atTop,
      (∃ W : Finset (Cube (2*n)),W+W=(D n)ᶜ ∧ W.card=rootSize (D n)) ∧
      |(rootSize (D n) : ℝ)/(2 : ℝ)^(n)-c| < δ := by
    obtain ⟨K,kp,ok⟩ := uniform δ pos
    exact (ok.and (zero.and (eventual_budget (fun n => (D n).card) small K kp))).mono
      (fun n h => h.1 (D n) h.2.1 h.2.2)
  exact ⟨(close 1 (by norm_num)).mono (fun n h => h.1), Metric.tendsto_nhds.mpr
    (fun δ pos => (close δ pos).mono (fun n h => by simpa only [Real.dist_eq] using h.2))⟩

theorem odd_scheduled (D : (n : ℕ) → Finset (Cube (2*n+1)))
    (zero : ∀ᶠ n : ℕ in atTop,0 ∉ D n)
    (small : Tendsto (fun n : ℕ => (((n+1)^2*(D n).card : ℕ) : ℝ)/(2 : ℝ)^n) atTop (𝓝 0)) :
    (∀ᶠ n : ℕ in atTop,∃ W : Finset (Cube (2*n+1)),W+W=(D n)ᶜ ∧ W.card=rootSize (D n)) ∧
      Tendsto (fun n : ℕ => (rootSize (D n) : ℝ)/(2 : ℝ)^(n+1)) atTop (𝓝 1) := by
  have close (δ : ℝ) (pos : 0 < δ) : ∀ᶠ n : ℕ in atTop,
      (∃ W : Finset (Cube (2*n+1)),W+W=(D n)ᶜ ∧ W.card=rootSize (D n)) ∧
      |(rootSize (D n) : ℝ)/(2 : ℝ)^(n+1)-1| < δ := by
    obtain ⟨K,kp,ok⟩ := odd_quadratic δ pos
    exact (ok.and (zero.and (eventual_budget (fun n => (D n).card) small K kp))).mono
      (fun n h => h.1 (D n) h.2.1 h.2.2)
  exact ⟨(close 1 (by norm_num)).mono (fun n h => h.1), Metric.tendsto_nhds.mpr
    (fun δ pos => (close δ pos).mono (fun n h => by simpa only [Real.dist_eq] using h.2))⟩

end Green51SharedLines

#print axioms Green51SharedLines.even_quadratic
#print axioms Green51SharedLines.odd_quadratic
#print axioms Green51SharedLines.eventual_budget
#print axioms Green51SharedLines.even_scheduled
#print axioms Green51SharedLines.odd_scheduled
