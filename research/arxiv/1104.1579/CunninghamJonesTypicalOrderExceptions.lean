import CunninghamJonesShiftedDivisorCover
import CunninghamJonesLargeSquareCover
import CunninghamJonesDegreeOrderBands
import CunninghamJonesDegreeDivisorTail

/-! Joint count of low orders, large square divisors, shifted gcd collisions, and divisor-rich degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real
open scoped Classical
noncomputable section

def orderExceptions (X u : ℕ) :=
  (squareMultipleCover (2^(u^6)) X ∪ shiftedMultipleCover (2^u) X) ∪
    (lowOrderCover X u ∪ manyDegreeDivisors (2^u) X)

theorem order_exception_count {X u : ℕ} (xp : 0<X) (up : 0<u) :
    (2:ℝ)^u*(orderExceptions X u).card≤4*X*(Nat.log 2 X+2:ℕ)^ (3:ℕ) := by
  let n := Nat.log 2 X
  let H := (n:ℝ)+2
  have hp : 1≤H := by dsimp [H];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn : 0≤H := by linarith
  have lh : 1+Real.log X≤H := by
    have cap : (X:ℝ)≤(2:ℝ)^(n+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le
    have z := log_le_log (by exact_mod_cast xp) cap
    rw [Real.log_pow] at z
    have log2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [H]
    push_cast at z
    nlinarith only [z,mul_le_mul_of_nonneg_left log2 (by positivity : 0≤(n:ℝ)+1)]
  have hc : H≤H^3 := by simpa only [pow_one] using pow_le_pow_right₀ hp (by decide : 1≤3)
  let V := (X:ℝ)*H^3
  have base : (X:ℝ)*(1+Real.log X)≤V := mul_le_mul_of_nonneg_left (lh.trans hc) (Nat.cast_nonneg _)
  have cube : (X:ℝ)*(1+Real.log X)^3≤V := by
    have lpos : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast xp : (1:ℝ)≤X)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) lh 3) (Nat.cast_nonneg _)
  have ulu : u≤u^6 := by simpa only [pow_one] using Nat.pow_le_pow_right up (by decide : 1≤6)
  let A := squareMultipleCover (2^(u^6)) X
  let B := shiftedMultipleCover (2^u) X
  let C := lowOrderCover X u
  let D := manyDegreeDivisors (2^u) X
  have av : (2:ℝ)^u*A.card≤V := by
    have s := large_square_count (2^(u^6)) X
    push_cast at s
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ulu) (Nat.cast_nonneg _)).trans (s.trans base)
  have bv : (2:ℝ)^u*B.card≤V := by
    have s := shifted_cover_count (2^u) X
    push_cast at s
    exact s.trans cube
  have cv : (2:ℝ)^u*C.card≤V := by
    have s : (2:ℝ)^(2*u)*C.card≤((n:ℝ)+1)*X := by exact_mod_cast low_order_cover_count X u
    have cost : (2:ℝ)^u≤2^(2*u) := pow_le_pow_right₀ (by norm_num) (by omega)
    have le : (n:ℝ)+1≤H^3 := (by dsimp [H];linarith : (n:ℝ)+1≤H).trans hc
    exact (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)).trans (s.trans (by
      dsimp [V];rw [mul_comm ((n:ℝ)+1)];exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)))
  have dv : (2:ℝ)^u*D.card≤V := by
    have s := many_divisors_count (2^u) X
    push_cast at s
    exact s.trans base
  have size : (orderExceptions X u).card≤(A.card+B.card)+(C.card+D.card) :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
  have cap := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size : ((orderExceptions X u).card:ℝ)≤_) (by positivity : 0≤(2:ℝ)^u)
  push_cast at cap ⊢
  change _≤4*X*H^3
  dsimp [V] at av bv cv dv
  nlinarith only [cap,av,bv,cv,dv]

#print axioms order_exception_count
end
end CunninghamChain.JonesFactorCounting
