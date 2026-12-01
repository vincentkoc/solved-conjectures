import Mathlib.Tactic

/-! Quantitative separation for two pairs of positive integers with the same sum of cubes. -/

set_option pp.fullNames true

namespace MagicSquares.CubeSpacing

/-- If the first and third power sums coincide, a positive pair is determined up to order. -/
theorem pair_rigidity {a b c d : ℤ} (hp : 0 < a+b) (h : a+b=c+d)
    (hc : a^3+b^3=c^3+d^3) : a=c ∨ a=d := by
  have factor : (3*(a+b))*((a-c)*(a-d))=0 := by
    have hd : d=a+b-c := by linarith
    rw [hd] at hc ⊢
    linear_combination hc
  exact mul_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (by positivity)) |>.imp sub_eq_zero.mp sub_eq_zero.mp

private def chordSlope (R H : ℤ) := 3*R^2+3*R*H+H^2

private def defect (R H u : ℤ) := u*(H-u)*(3*R+H+u)

private theorem cubic_chord (R H u : ℤ) :
    (R+u)^3 = R^3+chordSlope R H*u-defect R H u := by
  unfold chordSlope defect
  ring

private theorem chord_error {R H u : ℤ} (hR : 0 ≤ R) (hu : 0 ≤ u) (hH : u ≤ H) :
    0 ≤ defect R H u ∧ 4*defect R H u ≤ H^2*(3*R+2*H) := by
  have hh : 0 ≤ H := hu.trans hH
  have h₁ : 4*(u*(H-u)) ≤ H^2 := by nlinarith only [sq_nonneg (H-2*u)]
  constructor
  · unfold defect
    exact mul_nonneg (mul_nonneg hu (by omega)) (by omega)
  · unfold defect
    rw [←mul_assoc]
    exact mul_le_mul h₁ (by omega) (by omega) (sq_nonneg _)

/-- A root-sum difference k at an equal cube sum forces squared width greater than 2Rk. -/
theorem pair_gap {R H u v w z : ℤ} (hR : 0 < R)
    (hu : 0 ≤ u ∧ u ≤ H) (hv : 0 ≤ v ∧ v ≤ H)
    (hw : 0 ≤ w ∧ w ≤ H) (hz : 0 ≤ z ∧ z ≤ H)
    (hc : (R+u)^3+(R+v)^3=(R+w)^3+(R+z)^3) (hk : 0 < u+v-(w+z)) :
    2*R*(u+v-(w+z)) < H^2 := by
  have he (i : ℤ) (hi : 0 ≤ i ∧ i ≤ H) := chord_error hR.le hi.1 hi.2
  rw [cubic_chord R H u,cubic_chord R H v,cubic_chord R H w,cubic_chord R H z] at hc
  have dev : 2*chordSlope R H*(u+v-(w+z)) ≤ H^2*(3*R+2*H) := by
    linarith only [(he u hu).2,(he v hv).2,(he w hw).1,(he z hz).1,hc]
  have hH : 0 < H := by omega
  have slope : R*(3*R+2*H) < chordSlope R H := by
    unfold chordSlope
    nlinarith only [mul_pos hR hH,sq_nonneg H]
  have gap := mul_lt_mul_of_pos_right slope (show 0 < 2*(u+v-(w+z)) by omega)
  apply (mul_lt_mul_iff_left₀ (show 0 < 3*R+2*H by positivity)).mp
  linarith only [gap,dev]

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.pair_rigidity
#print axioms MagicSquares.CubeSpacing.pair_gap
