import Green51SparseFlatEntropy
import Mathlib.Data.Nat.Choose.Bounds

/-! # Capacity for almost complete matchings of distinct sums -/

open scoped Pointwise

open Green51SparseFlatMatchings
namespace Green51TypicalGraphDoubles

theorem cubic_room {j : ℕ} (large : 32 ≤ j) : (j+2)*(48*(j+4)^2+1) ≤ 2^j := by
  induction j, large using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih,hj,Nat.mul_le_mul_right (j^2) hj,Nat.mul_le_mul_right j hj]

theorem log_spare {j : ℕ} (large : 12 ≤ j) : 16*j+64 ≤ 2^j := by
  induction j, large using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2 j];omega

theorem balanced_parameters (m : ℕ) (large : 2^28 ≤ 2*m) :
    let d := 2*m
    let k := cut_dim d+1
    let b := 4*(k+3)
    let h := 3*b^2+1
    let t := 2^k-h
    4*k≤ m ∧ h+t=2^k ∧ 3+m+d*(k+1)+k*h≤t := by
  dsimp only
  let d := 2*m
  let L := Nat.log 2 d
  let J := Nat.log 2 (L+1)
  let j := L+J+7
  let k := j+1
  let h := 3*(4*(k+3))^2+1
  change 4*k≤ m ∧ h+(2^k-h)=2^k ∧ 3+m+d*(k+1)+k*h≤2^k-h
  have Lbig : 28≤L := Nat.le_log_of_pow_le (by decide) large
  have JL : J≤L := by have z := Nat.log_lt_self 2 (by omega : L+1≠0);dsimp [J];omega
  have cap : 16*L+64 ≤ d := (log_spare (by omega)).trans (Nat.pow_log_le_self 2 (show d≠0 by dsimp [d];omega))
  have small : 4*k≤ m := by dsimp [k,j,d] at *;omega
  have fit : (k+1)*h ≤ 2^j := by
    have v := cubic_room (j:=j) (by dsimp [j];omega)
    dsimp [h,k]
    convert v using 1 <;> ring
  have dp : d+1 ≤ 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) d
  have lp : L+1 ≤ 2^(J+1) := (Nat.lt_pow_succ_log_self (by decide) (L+1)).le
  have kup : k+1 ≤ 2*L+9 := by dsimp [k,j];omega
  have md : m ≤ d := by dsimp [d];omega
  have entropy : 3+m+d*(k+1)≤2^j := calc
    _ ≤ 32*(d+1)*(L+1) := by
      nlinarith only [Nat.mul_le_mul_left d kup,Nat.zero_le (d*L),Nat.zero_le L,md]
    _ ≤ 32*2^(L+1)*2^(J+1) := by gcongr
    _ = 2^j := by dsimp [j];simp only [pow_add];ring
  have total : 2^k=2^j*2 := pow_succ 2 j
  rw [Nat.add_mul,one_mul] at fit
  omega

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.cubic_room
#print axioms Green51TypicalGraphDoubles.log_spare
#print axioms Green51TypicalGraphDoubles.balanced_parameters
