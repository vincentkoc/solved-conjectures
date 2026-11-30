import QuasiperfectFiniteCount

/-! # Quasiperfect counts at arbitrary fixed power cutoffs -/

open Nat Filter
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

/-- On every fixed power scale T^(8k), the loss above the quarter power is
only T³. The starting point may depend on k. -/
theorem power_count (j : ℕ) : ∀ᶠ T : ℕ in atTop,
    ((quasiperfects (T^(8*(j+1)))).card : ℝ) ≤ 5*(T:ℝ)^(2*(j+1)+3) := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (2^(2^(3*(8*(j+1)*(j+1)+1)))),
    eventually_ge_atTop (2^(2^(3*(16*(j+1)+1))))] with T hT h1 h2
  have ht : 0 < T := by omega
  have scale : (2*T)*(T^j)^2 ≤ T^(2*(j+1)) := by
    calc
      _ ≤ (T*T)*(T^j)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)
      _ = T^(2*j)*T^2 := by rw [← pow_mul, Nat.mul_comm j 2]; ring
      _ = _ := by rw [← pow_add]; congr 1
  have hd (a : ℕ) (ha : 0 < a) (hs : a ≤ (T^(4*(j+1)))^4) : a.divisors.card ≤ T := by
    have hb : a ≤ T^(16*(j+1)) := by
      convert hs using 1; rw [← pow_mul]; congr 1; ring
    simpa using CunninghamChain.JonesOrderSparsity.divisors_pow_le
      (N := T) (B := 16*(j+1)) (K := 1) (by decide) ha hb (by simpa using h2)
  have hc := finite_count T (j+1) (T^j) ht (by omega) (pow_pos ht _) scale h1 hd
  have hpow : (T^(4*(j+1)))^2 = T^(8*(j+1)) := by rw [← pow_mul]; congr 1; ring
  rw [hpow] at hc
  push_cast at hc
  apply hc.trans
  let t : ℝ := T
  let v := t^j
  have hp : 0 < v := by dsimp [v,t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ T by omega)
  have hx (b : ℕ) : t^(b*(j+1)) = v^b*t^b := by
    rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm b j, pow_mul]
  change t^(2*(j+1)) + t*(t^(4*(j+1))*(2/v^2) + t^(2*(j+1))*((t+1)*t)) ≤ 5*t^(2*(j+1)+3)
  rw [pow_add,hx 2,hx 4]
  have he : v^4*t^4*(2/v^2) = 2*v^2*t^4 := by field_simp
  rw [he]
  have a : v^2*t^2 ≤ v^2*t^2*t^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1)
  have b : (t+1)*t ≤ 2*t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ t by linarith)]
  calc
    _ ≤ v^2*t^2*t^3+t*(2*v^2*t^4+v^2*t^2*(2*t^2)) := by gcongr
    _ = _ := by ring

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.power_count
