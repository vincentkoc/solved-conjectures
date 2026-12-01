import Mathlib

/-! A closed integer threshold for exponential growth against a fixed polynomial. -/
namespace CunninghamChain.JonesUnitEquations

def growthCutoff (C H : ℕ) : ℕ := (C+1)*(H*(C+1)^C+1)

theorem exp_dominates {b C H : ℕ} (large : growthCutoff C H≤b) :
    H*(b+1)^C<2^b := by
  let k:=C+1
  let s:=b/k
  have hk : 0<k := by dsimp [k];omega
  have ks : k*s≤b := Nat.mul_div_le b k
  have sk : H*k^C+1 ≤ s := (Nat.le_div_iff_mul_le hk).mpr (by simpa [growthCutoff,k,Nat.mul_comm] using large)
  have rem:=Nat.mod_lt b hk
  have decomp:=Nat.div_add_mod b k
  change k*s+b%k=b at decomp
  have next : b+1≤k*(s+1) := by rw [Nat.mul_succ];omega
  calc
    H*(b+1)^C ≤ H*(k*(s+1))^C := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left next _)
    _ = (H*k^C)*(s+1)^C := by rw [mul_pow];ring
    _ < (s+1)*(s+1)^C := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (s+1)^k := by dsimp [k];ring
    _ ≤ (2^s)^k := Nat.pow_le_pow_left s.lt_two_pow_self _
    _ = 2^(k*s) := by rw [←pow_mul,Nat.mul_comm s]
    _ ≤ 2^b := Nat.pow_le_pow_right (by decide) ks

#print axioms exp_dominates
end CunninghamChain.JonesUnitEquations
