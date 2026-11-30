import Green39SquareSpacingScales

/-! # Vanishing finite-population errors for square-root samples -/

open Filter Real Green39SquareSpacingScales Green39SquareSliceDepthLimit
open Green39CouponWindowScale Green39UniformSpacingApproximation
open scoped Topology

namespace Green39SquareSpacingBudget

theorem bound {p k m t j : ℕ} {h : ℝ} (kp : 2 ≤ k) (square : k^2 ≤ p)
    (hl : 1 ≤ h) (inside : t < m) (length : (m:ℝ) ≤ 2*k*h)
    (short : (4*(j:ℝ)+1)*h ≤ (k:ℝ)/4) :
    j*(m+t)<p-k ∧ penalty (p-1) (k-1) (j*(m+t)) ≤ 8*(4*(j:ℝ)+1)^2*h^2/k := by
  let x : ℝ := k
  let C : ℝ := 4*j+1
  have xp : 0<x := by dsimp [x]; exact_mod_cast (show 0<k by omega)
  have pp : 1≤p := by nlinarith
  have k2 : (2:ℝ) ≤ x := by dsimp [x]; exact_mod_cast kp
  have ppow : x^2 ≤ (p:ℝ) := by dsimp [x]; exact_mod_cast square
  have size : x^2/2 ≤ ((p-1:ℕ):ℝ) := by
    push_cast [Nat.cast_sub pp]
    nlinarith [sq_nonneg (x-2)]
  have ta : (t:ℝ) ≤ m := by exact_mod_cast inside.le
  have bound₁ : (m:ℝ)+t ≤ 4*x*h := by linarith only [length,ta]
  have sample : ((k-1:ℕ):ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.sub_le k 1
  have changeH : x ≤ x*h := le_mul_of_one_le_right xp.le hl
  have budget : ((j*(m+t):ℕ):ℝ)+(k-1:ℕ) ≤ C*x*h := by
    push_cast
    dsimp [C]
    have jg := mul_le_mul_of_nonneg_left bound₁ (show 0 ≤ (j:ℝ) by positivity)
    linarith only [jg,sample,changeH]
  constructor
  · have ma := mul_le_mul_of_nonneg_right short xp.le
    have lt : ((j*(m+t):ℕ):ℝ)+(k-1:ℕ) < ((p-1:ℕ):ℝ) := by
      change C*h ≤ x/4 at short
      change C*h*x ≤ x/4*x at ma
      nlinarith only [size,budget,ma,sq_pos_of_pos xp]
    have nn : j*(m+t)+(k-1) < p-1 := by exact_mod_cast lt
    omega
  · exact penalty_le xp (by linarith) (show (0:ℝ) ≤ 4*(j:ℝ)+1 by positivity) size sample budget short

theorem cost (p k m t : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (squares : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (inside : ∀ᶠ u in atTop, t u < m u)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c)) (j : ℕ) :
    (∀ᶠ u in atTop, j*(m u+t u)<p u-k u) ∧
      Tendsto (fun u => penalty (p u-1) (k u-1) (j*(m u+t u))) atTop (𝓝 0) := by
  have lens := (lengths k m grow center).2
  have logs := log_top.comp grow
  have small := ((log_loss 1).comp grow).const_mul (4*(j:ℝ)+1)
  rw [mul_zero] at small
  have both : ∀ᶠ u in atTop, j*(m u+t u)<p u-k u ∧
      penalty (p u-1) (k u-1) (j*(m u+t u)) ≤ 8*(4*(j:ℝ)+1)^2*(log (k u))^2/k u := by
    filter_upwards [grow.eventually_ge_atTop 2,logs.eventually_ge_atTop 1,squares,inside,lens,
      small.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with u kp hl sq hm len sm
    have pos : 0 < (k u:ℝ) := by exact_mod_cast (show 0<k u by omega)
    have adj : ((4*(j:ℝ)+1)*log (k u))/(k u:ℝ)<1/4 := by
      simpa only [Function.comp_apply,pow_one,mul_div_assoc] using sm
    change 1 ≤ log (k u) at hl
    apply bound kp sq.1 hl hm len
    linarith only [(div_lt_iff₀ pos).mp adj]
  refine ⟨both.mono fun _ h => h.1,?_⟩
  have upper := ((log_loss 2).comp grow).const_mul (8*(4*(j:ℝ)+1)^2)
  rw [mul_zero] at upper
  apply squeeze_zero' (Eventually.of_forall fun u => by dsimp [penalty]; positivity) _ upper
  filter_upwards [both] with u h
  simpa only [Function.comp_apply,mul_div_assoc] using h.2

#print axioms bound
#print axioms cost

end Green39SquareSpacingBudget
