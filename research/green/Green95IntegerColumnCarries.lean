import Mathlib

/-! Base-column carries recovered directly from the two natural numbers. -/

namespace Green95IntegerColumnCarries

def digit (g x i : ℕ) := x / g^i % g
def carry (g a b i : ℕ) := (a+b) / g^i - (a / g^i + b / g^i)

theorem carry_zero (g a b : ℕ) : carry g a b 0 = 0 := by simp [carry]

theorem carry_le_one (g a b i : ℕ) : carry g a b i ≤ 1 := by
  have := Nat.add_div_le_div_add_div_add_one a b (g^i)
  unfold carry
  omega

theorem quotient (g a b i : ℕ) :
    a / g^i + b / g^i + carry g a b i = (a+b) / g^i := by
  have : a / g^i + b / g^i ≤ (a+b) / g^i := Nat.div_add_div_le_add_div
  unfold carry
  omega

theorem digit_decomposition (g x i : ℕ) :
    g * (x / g^(i+1)) + digit g x i = x / g^i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod _ _

theorem addition (g a b i : ℕ) :
    digit g a i + digit g b i + carry g a b i =
      digit g (a+b) i + g * carry g a b (i+1) := by
  have hn := congrArg (g * ·) (quotient g a b (i+1))
  simp only [Nat.mul_add] at hn
  have ha := digit_decomposition g a i
  have hb := digit_decomposition g b i
  have hs := digit_decomposition g (a+b) i
  have h := quotient g a b i
  omega

theorem next_carry {g : ℕ} (hg : 0 < g) (a b i : ℕ) :
    carry g a b (i+1) = (digit g a i + digit g b i + carry g a b i) / g := by
  rw [addition, Nat.add_mul_div_left _ _ hg, digit, Nat.div_eq_of_lt (Nat.mod_lt _ hg), zero_add]

theorem raw_sum_eq {g a b x y i : ℕ} (hs : a+b = x+y)
    (h₀ : carry g a b i = carry g x y i)
    (h₁ : carry g a b (i+1) = carry g x y (i+1)) :
    digit g a i + digit g b i = digit g x i + digit g y i := by
  have h := addition g a b i
  rw [hs, h₀, h₁, ← addition g x y i] at h
  omega

end Green95IntegerColumnCarries
