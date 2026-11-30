import Green51UnbalancedFlatEntropy
import Mathlib.Tactic

/-! # Binary probability bounds for large and multiple-hit blocks -/

open scoped Pointwise

namespace Green51RectangularGraphFlats

theorem exp_le {i j : ℕ} (h : i≤j) : (2:ℝ)^i≤2^j := pow_le_pow_right₀ (by norm_num) h

theorem scale_first {m k h : ℕ} {P u : ℝ} (p : 0≤P) (v : 0≤u) (hp : P≤2^(k+1)) (hv : u≤2^k)
    (room : 2*k+1+h≤ m) : 2^h*(P*u/(2:ℝ)^m)≤1 := by
  rw [←mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ (2:ℝ)^h*(2^(k+1)*2^k) := by gcongr
    _ = 2^(2*k+1+h) := by rw [←pow_add,←pow_add];congr 1;omega
    _ ≤ _ := exp_le room

theorem scale_second {m k h : ℕ} {P u M : ℝ} (p : 0≤P) (v : 0≤u) (n : 0≤M)
    (hp : P≤2^(k+1)) (hv : u≤2^k) (hn : M≤2^(m+1)) (room : m+1+2*(2*k+1)+h≤2*m) :
    2^h*(M*(P*u/(2:ℝ)^m)^2)≤1 := by
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ (2:ℝ)^h*(2^(m+1)*(2^(k+1)*2^k)^2) := by gcongr
    _ = 2^(m+1+2*(2*k+1)+h) := by
      rw [←pow_add,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega
    _ ≤ (2^m)^2 := by rw [←pow_mul,Nat.mul_comm m];exact exp_le room

theorem block_terms {g m h r : ℕ} {P u M : ℝ} (p : 0≤P) (v : 0≤u) (n : 0≤M)
    (hn : M≤2^(m+1)) (s : 2^h*(P*u/(2:ℝ)^m)≤1)
    (d : 2^h*(M*(P*u/(2:ℝ)^m)^2)≤1) (exp : g+(m+1)≤h*r) :
    (2:ℝ)^g*(M*(P*u/(2:ℝ)^m)^r)≤1 ∧ (2:ℝ)^g*(M*(P*u/2^m)^2)^r≤1 := by
  let a := P*u/(2:ℝ)^m
  have pos : 0≤a := by dsimp [a];positivity
  have one := pow_le_pow_left₀ (by positivity : 0≤2^h*a) s r
  have two := pow_le_pow_left₀ (by positivity : 0≤2^h*(M*a^2)) d r
  rw [mul_pow,one_pow,←pow_mul] at one two
  have room : (2:ℝ)^g*M ≤ 2^(h*r) := calc
    (2:ℝ)^g*M ≤ (2:ℝ)^g*2^(m+1) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ ≤ (2:ℝ)^(h*r) := by rw [←pow_add];exact exp_le exp
  refine ⟨?_,?_⟩
  · change _*(M*a^r)≤1
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right room (by positivity)).trans one
  · exact (mul_le_mul_of_nonneg_right (exp_le (by omega : g≤h*r)) (by positivity)).trans two

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.exp_le
#print axioms Green51RectangularGraphFlats.scale_first
#print axioms Green51RectangularGraphFlats.scale_second
#print axioms Green51RectangularGraphFlats.block_terms
