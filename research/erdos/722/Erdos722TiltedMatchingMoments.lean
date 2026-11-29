import Erdos722QuadraticMatchingBudget

/-! # Higher exponential moments for disjoint subline matches -/
namespace Erdos722.BlockRefinements
open Real
noncomputable section

/-- Bernoulli's inequality converts the known moment cost at one to any integer tilt. -/
theorem tilted_square_moment {q : ℕ} (hq : 64≤q) (z : ℕ) :
    (1+(z:ℝ)/(((q/4-3).choose 2:ℕ):ℝ))^((q/8)*(q*(q^2+1)))≤(2:ℝ)^(64*q^2*z) := by
  let D : ℝ := (q/4-3).choose 2
  let N := (q/8)*(q*(q^2+1))
  have nonneg : 0≤D := Nat.cast_nonneg _
  have step : 1+(z:ℝ)/D≤(1+1/D)^z := by
    simpa only [div_eq_mul_inv,one_mul] using
      one_add_mul_le_pow (show -2≤1/D from le_trans (by norm_num : (-2:ℝ)≤0) (by positivity)) z
  have prior : (1+1/D)^N≤(2:ℝ)^(64*q^2) := square_moment_cost hq
  calc
    _ ≤ ((1+1/D)^z)^N := pow_le_pow_left₀ (by positivity) step _
    _ = ((1+1/D)^N)^z := by rw [←pow_mul,←pow_mul,Nat.mul_comm z N]
    _ ≤ ((2:ℝ)^(64*q^2))^z := pow_le_pow_left₀ (by positivity) prior _
    _ = _ := (pow_mul ..).symm

/-- After paying for relabellings, colours, moment cost and integer rounding, a sixteenfold
family-size exponent is available for each unit of the tradeoff parameter. -/
theorem tilted_exponent_room {q d k a : ℕ} (q2 : 2≤q) (ha : 1≤a) (hk : 1≤k)
    (fit : 16*2^k≤d) :
    16*a*d*q^2 + ((4*d+1)*(q^2+1)+4*d+64*q^2*(2^k-1)) ≤
      k*((32*a*d*q^2)/k) := by
  have q4 : 4≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul q2 q2
  have pk : k<2^k := Nat.lt_two_pow_self
  have dk : k≤d := by omega
  have perm := Nat.mul_le_mul (by omega : 4*d+1≤5*d) (by omega : q^2+1≤2*q^2)
  have palette := Nat.mul_le_mul_left d q4
  have zpay : 64*(2^k-1)≤4*d := by omega
  have moment := Nat.mul_le_mul_right (q^2) zpay
  have rem := Nat.mod_lt (32*a*d*q^2) hk
  have quotient := Nat.div_add_mod (32*a*d*q^2) k
  have aroom : d*q^2≤a*(d*q^2) := by simpa only [one_mul] using Nat.mul_le_mul_right (d*q^2) ha
  have kcost : k≤d*q^2 := dk.trans (by have := Nat.mul_le_mul_left d (by omega : 1≤q^2);omega)
  have budget : 16*a*d*q^2+((4*d+1)*(q^2+1)+4*d+64*q^2*(2^k-1))+k≤32*a*d*q^2 := by
    nlinarith only [perm,palette,moment,aroom,kcost]
  omega

#print axioms tilted_square_moment
#print axioms tilted_exponent_room
end
end Erdos722.BlockRefinements
