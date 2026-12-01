import Green51ThinMaskSeedBounds
import Green51MaskSizeCoefficients

/-! # Uniform transfer of the full basis constant down to a fourth-logarithm loss -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33PowerBasisMinimum Green51MaskLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem fourth_power_coefficient (j : ℕ) {c : ℝ}
    (baseline : Tendsto (fun n : ℕ => (minimum (Cube (2*n+j)) false 1 : ℝ)/(2 : ℝ)^n)
      atTop (𝓝 c)) (δ : ℝ) (tol : 0 < δ) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube (2*n+j)),0 ∉ D →
      K*(n+1)^4*D.card ≤ 2^n →
      (∃ W : Finset (Cube (2*n+j)),W+W=Dᶜ ∧ W.card=rootSize D) ∧
        |(rootSize D : ℝ)/(2 : ℝ)^n-c| < δ := by
  have van : Tendsto (fun n : ℕ => (3 : ℝ)/(2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have augmented := baseline.add van
  rw [add_zero] at augmented
  obtain ⟨b,up⟩ := (augmented.eventually_lt_const (show c<c+δ by linarith)).exists
  obtain ⟨B,full,szB⟩ := exists_minimum (H := Cube (2*b+j)) false
    (show 1 ≤ Fintype.card (Cube (2*b+j)) from Fintype.card_pos)
  have upper : ((B.card : ℝ)+3)/(2 : ℝ)^b < c+δ := by
    rw [szB,add_div]
    exact up
  obtain ⟨M,mstep⟩ := eventually_atTop.mp (thin_mask_seed B ((sum_univ_iff B).mpr full))
  obtain ⟨l,ltl⟩ := exists_nat_gt (4/δ)
  let r := l+1
  let v := seedRate (2*b+j) (B.card+2)
  let K := 2^b*v+r
  have rp : 0 < (r : ℝ) := by dsimp [r];positivity
  have delta : 4 < (r : ℝ)*δ := by
    have lt := (div_lt_iff₀ tol).mp ltl
    dsimp [r];push_cast;linarith
  refine ⟨K,by dsimp [K,r];positivity,?_⟩
  filter_upwards [eventually_ge_atTop (b+M),eventually_ge_atTop r,
    baseline.eventually_const_lt (show c-δ/2<c by linarith)] with n large rn lower
  intro D zero bd
  let m := n-b
  have bm : b+m=n := by dsimp [m];omega
  have dim : 2*b+j+2*m=2*n+j := by omega
  have rate : v*(m+1)^4*D.card ≤ 2^m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [←pow_add,bm]
    calc
      _ = (2^b*v)*(m+1)^4*D.card := by ring
      _ ≤ K*(n+1)^4*D.card := Nat.mul_le_mul_right D.card (Nat.mul_le_mul
        (Nat.le_add_right ..) (Nat.pow_le_pow_left (by omega) _))
      _ ≤ _ := bd
  have h := mstep m (show M ≤ m by dsimp [m];omega)
  rw [dim] at h
  obtain ⟨V,veq,vc⟩ := h D zero rate
  obtain ⟨witness,cost⟩ := attained veq
  have small : ((D.card : ℝ)+1)/(2 : ℝ)^n < δ/2 := by
    have first : D.card*r ≤ 2^n := by
      rw [Nat.mul_comm]
      apply (Nat.mul_le_mul_right D.card _).trans bd
      exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have second : r ≤ 2^n := rn.trans (Nat.lt_two_pow_self (n := n)).le
    have x : (D.card : ℝ)*r ≤ (2 : ℝ)^n := by exact_mod_cast first
    have y : (r : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast second
    have scale : 0 < (2 : ℝ)^n := by positivity
    apply (div_lt_iff₀ scale).mpr
    apply lt_of_mul_lt_mul_right _ rp.le
    nlinarith only [x,y,mul_pos (by linarith : 0 < (r : ℝ)*δ-4) scale]
  refine ⟨witness,abs_lt.mpr ⟨?_,?_⟩⟩
  · obtain ⟨W,eq,sz⟩ := witness
    have bound := minimum_lower D W eq
    rw [sz] at bound
    have lo : (minimum (Cube (2*n+j)) false 1 : ℝ) ≤ (rootSize D : ℝ)+D.card+1 := by exact_mod_cast bound
    have h := div_le_div_of_nonneg_right lo (show 0 ≤ (2 : ℝ)^n by positivity)
    rw [add_div,add_div] at h
    rw [add_div] at small
    change c-δ/2 < (minimum (Cube (2*n+j)) false 1 : ℝ)/(2 : ℝ)^n at lower
    linarith
  · have bd' : (rootSize D : ℝ) ≤ ((B.card : ℝ)+3)*(2 : ℝ)^m := by exact_mod_cast cost.trans vc
    have poweq : (2 : ℝ)^n=(2 : ℝ)^b*2^m := by rw [←pow_add,bm]
    have goal : (rootSize D : ℝ)/(2 : ℝ)^n ≤ ((B.card : ℝ)+3)/(2 : ℝ)^b := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),poweq]
      nlinarith [mul_le_mul_of_nonneg_right bd' (show 0 ≤ (2 : ℝ)^b by positivity)]
    linarith

end Green51SharedLines

#print axioms Green51SharedLines.fourth_power_coefficient
