import Green51UnbalancedFlatEntropy
import Mathlib.Tactic

/-! # Power estimates for moving graph representation counts -/

open scoped Pointwise

open Green51SparseFlatMatchings Green51RectangularGraphFlats
namespace Green51PolynomialPopularFlats

def upper_level (n j : ℕ) := Nat.log 2 n-j+5*Nat.log 2 (Nat.log 2 n+1)+64

theorem small_threshold {n j : ℕ} (jl : j≤Nat.log 2 n)
    (small : j≤4*Nat.log 2 (Nat.log 2 n+1)+50) : block_dim n≤upper_level n j := by
  unfold block_dim cut_dim upper_level;omega

theorem large_product {n j : ℕ} (jl : j≤Nat.log 2 n) :
    131072*n*(Nat.log 2 n+1)^3≤2^j*2^(upper_level n j) := by
  let L := Nat.log 2 n
  let s := L+1
  let l := Nat.log 2 s
  have v : n≤2^(L+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) n).le
  have u : s≤2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) s).le
  change 2^17*n*s^3≤2^j*2^(L-j+5*l+64)
  calc
    _ ≤ 2^17*2^(L+1)*(2^(l+1))^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ v) (Nat.pow_le_pow_left u 3)
    _ = 2^(17+(L+1)+(l+1)*3) := by rw [←pow_mul,←pow_add,←pow_add]
    _ ≤ _ := by
      rw [←pow_add];apply Nat.pow_le_pow_right (by decide)
      change j≤L at jl;omega

theorem threshold_square {n j : ℕ} (big : 4*Nat.log 2 (Nat.log 2 n+1)+50<j) :
    65536*(Nat.log 2 n+1)^2≤2^j := by
  let s := Nat.log 2 n+1
  let l := Nat.log 2 s
  have u : s≤2^(l+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) s).le
  change 2^16*s^2≤2^j
  calc
    _ ≤ 2^16*(2^(l+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)
    _ = 2^(16+(l+1)*2) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by apply Nat.pow_le_pow_right (by decide);change 4*l+50<j at big;omega

theorem scaled_room {r g n s h u : ℕ} (high : 2≤u) (rb : r≤32*s) (gb : g≤8*n*s)
    (one : 131072*n*s^3≤h*u) (two : 65536*s^2≤h) : 4*r^2*(g+4*u)≤h*(u-1) := by
  have v := Nat.mul_le_mul (Nat.pow_le_pow_left rb 2) (Nat.add_le_add_right gb (4*u))
  have q := Nat.mul_le_mul_right u two
  have power := Nat.mul_le_mul_left h (show 2≤u from high)
  have eq : u-1+1=u := by omega
  have restore := congrArg (h*·) eq
  nlinarith only [v,q,one,power,restore]

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.upper_level
#print axioms Green51PolynomialPopularFlats.small_threshold
#print axioms Green51PolynomialPopularFlats.large_product
#print axioms Green51PolynomialPopularFlats.threshold_square
#print axioms Green51PolynomialPopularFlats.scaled_room
