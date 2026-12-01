import CunninghamJonesIntegralQuadraticHorner

/-! The polynomial part of 4^13 times the square root of the degree-26 geometric sum. -/
namespace CunninghamChain.JonesQuadraticTrace

def squarePart : List ℤ := [
  10400600,
  10816624,
  11286912,
  11824384,
  12446720,
  13178880,
  14057472,
  15138816,
  16515072,
  18350080,
  20971520,
  25165824,
  33554432,
  67108864]
def squareError : List ℤ := [
  108172480360000,
  -4278600868221696,
  -4151818958718720,
  -4013465684459520,
  -3861498701291520,
  -3693278564843520,
  -3505299237765120,
  -3292737998684160,
  -3048648537538560,
  -2762370774466560,
  -2415950624194560,
  -1974264932597760,
  -1346089726771200]

theorem square_certificate {R : Type*} [CommRing R] (z : R) :
    value z squarePart ^ 2 - (67108864:R)^2*(z*value z (List.replicate 26 1)) =
      value z squareError := by
  simp only [squarePart,squareError,value,List.replicate_succ,List.replicate_zero,
    Int.cast_ofNat,Int.cast_neg,Int.cast_one]
  ring

def lengthBound : List ℤ → ℕ
  | [] => 0
  | a::l => a.natAbs + lengthBound l

theorem norm_value (z : ℂ) (hz : 1 ≤ ‖z‖) (l : List ℤ) (n : ℕ) (h : l.length ≤ n+1) :
    ‖value z l‖ ≤ (lengthBound l:ℝ)*‖z‖^n := by
  induction l generalizing n with
  | nil => simp [value,lengthBound]
  | cons a l ih =>
    cases n with
    | zero =>
      have empty : l=[] := List.length_eq_zero_iff.mp (by simpa using h)
      subst l
      simp [value,lengthBound]
    | succ n =>
      have tail := ih n (by simpa using h)
      have pow1 : 1 ≤ ‖z‖^(n+1) := one_le_pow₀ hz
      calc
        ‖value z (a::l)‖ ≤ ‖(a:ℂ)‖+‖z*value z l‖ := norm_add_le _ _
        _ ≤ (a.natAbs:ℝ)*‖z‖^(n+1)+‖z‖*((lengthBound l:ℝ)*‖z‖^n) := by
          rw [norm_mul]
          apply add_le_add _ (mul_le_mul_of_nonneg_left tail (norm_nonneg _))
          simpa using (le_mul_of_one_le_right (by positivity : 0 ≤ (a.natAbs:ℝ)) pow1)
        _ = (lengthBound (a::l):ℝ)*‖z‖^(n+1) := by simp [lengthBound,pow_succ]; ring

theorem error_bound (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖value z squareError‖ ≤ 38452197089912896*‖z‖^12 := by
  simpa only [show lengthBound squareError=38452197089912896 by decide,Nat.cast_ofNat] using
    norm_value z hz squareError 12 (by decide)

#print axioms error_bound
end CunninghamChain.JonesQuadraticTrace
