import Erdos722TiltedMatchingMoments

/-! Integer budgets for a family of the original size with two deviation constraints. -/
namespace Erdos722.BlockRefinements
noncomputable section

theorem quadratic_permutation_fee {q d : ℕ} (hq : 2≤q) (hd : 1≤d) :
    (4*d+1)*(q^2+1)≤7*d*q^2 := by
  have q4 : 4≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul hq hq
  have h := Nat.mul_le_mul_right (q^2+1) (by omega : 4*d+1≤5*d)
  have l := Nat.mul_le_mul_left d (by omega : 5*(q^2+1)≤7*q^2)
  nlinarith only [h,l]

theorem two_sided_exponent_room {q d a k : ℕ} (hq : 2≤q) (ha : 1≤a) (hk : 1≤k)
    (fit : 16*2^k≤d) :
    2+16*a*d*q^2+((4*d+1)*(q^2+1)+4*d+64*q^2*(2^k-1))≤k*((32*a*d*q^2)/k) := by
  have q4 : 4≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul hq hq
  have pk : k<2^k := Nat.lt_two_pow_self
  have hd : 1≤d := by omega
  have perm := quadratic_permutation_fee hq hd
  have palette := Nat.mul_le_mul_left d q4
  have zpay := Nat.mul_le_mul_right (q^2) (by omega : 64*(2^k-1)≤4*d)
  have rem := Nat.mod_lt (32*a*d*q^2) hk
  have quotient := Nat.div_add_mod (32*a*d*q^2) k
  have ar :=  Nat.mul_le_mul_right (d*q^2) ha
  have budget : 2+16*a*d*q^2+((4*d+1)*(q^2+1)+4*d+64*q^2*(2^k-1))+k≤32*a*d*q^2 := by
    nlinarith only [perm,palette,zpay,ar,show k+2≤d by omega]
  omega

theorem two_sided_lower_fee {q d a : ℕ} (hq : 2≤q) (hd : 1≤d) (ha : 1≤a) :
    2+16*a*d*q^2+(4*d+1)*(q^2+1)≤24*a*d*q^2 := by
  have perm := quadratic_permutation_fee hq hd
  have q4 : 4≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul hq hq
  have lo := Nat.mul_le_mul hd q4
  have ar :=  Nat.mul_le_mul_right (d*q^2) ha
  nlinarith only [perm,lo,ar]

#print axioms quadratic_permutation_fee
#print axioms two_sided_exponent_room
#print axioms two_sided_lower_fee
end
end Erdos722.BlockRefinements