import AlmostPerfectFiniteCount

/-! # Counting the negative unit shift on fixed power scales -/

open Nat Filter
namespace AlmostPerfectNumbers.NegativeShift

/-- Fixed power cutoffs have only a fixed additive loss in the exponent of T. -/
theorem power_count (j : ℕ) : ∀ᶠ T : ℕ in atTop,
    ((solutions (T^(8*(j+2)))).card : ℝ) ≤ 17*(T:ℝ)^(2*j+10) := by
  let k := j+2
  let B := 16*k+2
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (2^(2^(3*(8*k*k+1)))),
    eventually_ge_atTop (2^(2^(3*(B+1))))] with T hT h1 h2
  have ht : 0<T := by omega
  have two : 2≤T := by omega
  have scale : 4*T^2*(T^j)^2 ≤ T^(2*j+3) := by
    calc
      _ ≤ T*T^2*(T^j)^2 := by gcongr
      _ = _ := by rw [pow_add,← pow_mul,Nat.mul_comm j 2]; ring
  have cap : 2*T^(2*j+3) ≤ T^(2*k) := by
    calc
      _ ≤ T^(2*j+3)*T := by rw [mul_comm 2]; gcongr
      _ = _ := by rw [← pow_succ]; congr 1
  have tau (a : ℕ) (hp : 0<a) (hu : a≤4*(T^(4*k))^4) : a.divisors.card≤T := by
    have bnd : a≤T^B := by
      apply hu.trans
      calc
        _ ≤ T^2*(T^(4*k))^4 := by gcongr; nlinarith
        _ = _ := by rw [← pow_mul,← pow_add]; congr 1; dsimp [B]; omega
    simpa using CunninghamChain.JonesOrderSparsity.divisors_pow_le
      (N:=T) (B:=B) (K:=1) (by decide) hp bnd (by simpa using h2)
  have hc := finite_count ht (show 0<k by dsimp [k]; omega) (pow_pos ht j)
    (pow_pos ht (2*j+3)) cap scale h1 tau
  have expEq : (T^(4*k))^2 = T^(8*(j+2)) := by rw [← pow_mul]; congr 1; dsimp [k]; omega
  rw [expEq] at hc
  push_cast at hc
  apply hc.trans
  let t : ℝ := T
  let v := t^j
  have ht' : 2≤t := by dsimp [t]; exact_mod_cast two
  have ht1 : 1≤t := by linarith
  have vp : 0<v := pow_pos (by linarith) _
  have p (m b : ℕ) : t^(m*j+b) = v^m*t^b := by rw [pow_add,Nat.mul_comm m j,pow_mul]
  have e2 : 2*k=2*j+4 := by dsimp [k]; omega
  have e4 : 4*k=4*j+8 := by dsimp [k]; omega
  change t^(2*j+3)+2*(t+2)*t*(t^(4*k)*(2/v^2)+t^(2*k)*((t+1)*t)) ≤ 17*t^(2*j+10)
  rw [e4,e2,p 2 3,p 4 8,p 2 4,p 2 10]
  have term : v^4*t^8*(2/v^2)=2*v^2*t^8 := by field_simp
  rw [term]
  have mono (m n : ℕ) (h : m≤n) : t^m≤t^n := pow_le_pow_right₀ ht1 h
  have short : v^2*t^3 ≤ v^2*t^10 := mul_le_mul_of_nonneg_left (mono 3 10 (by decide)) (sq_nonneg _)
  have carrier : v^2*t^4*((t+1)*t) ≤ 2*v^2*t^8 := by
    calc
      _ ≤ v^2*t^4*((2*t)*t) := by gcongr <;> linarith
      _ = 2*v^2*t^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono 6 8 (by decide)) (by positivity)
  calc
    _ ≤ v^2*t^10+2*(2*t)*t*(2*v^2*t^8+2*v^2*t^8) := by gcongr <;> linarith
    _ = _ := by ring

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.power_count
