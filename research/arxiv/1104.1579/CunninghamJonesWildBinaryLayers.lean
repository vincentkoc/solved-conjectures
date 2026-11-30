import CunninghamJonesBinaryReductionCount

/-! Root multiplicities of the binary limiting model at zero and one. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem odd_part_binary (d h : ℕ) : (X^(2^h*d)-1:Binary)=(X^d-1)^(2^h) := by
  rw [sub_pow_char_pow (p:=2),←pow_mul,Nat.mul_comm d,one_pow]

theorem no_binary_double_zero {j : ℕ} (pos : 0<j) :
    ¬ (X:Binary)*X∣X*(X^j-1) := by
  intro div
  have single : (X:Binary)∣X^j-1 := (mul_dvd_mul_iff_left X_ne_zero).mp div
  obtain ⟨k,hk⟩ := single
  have := congrArg (Polynomial.eval (0:ZMod 2)) hk
  simp [zero_pow pos.ne'] at this

theorem odd_binary_root_one {d : ℕ} (odd : Odd d) :
    rootMultiplicity 1 (X^d-1:Binary)≤1 := by
  have nz : (X^d-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
  have sf := (X_pow_sub_one_separable_iff.mpr (ZMod.natCast_ne_zero_iff_odd.mpr odd)).squarefree
  apply (rootMultiplicity_le_iff nz 1 1).mpr
  intro twice
  have unit := sf (X-C 1) (by simpa [pow_two] using twice)
  exact (irreducible_X_sub_C (1:ZMod 2)).not_isUnit unit

theorem no_binary_triple_one {d : ℕ} (odd : Odd d) :
    ¬ (X-1:Binary)^3∣X*(X^(2*d)-1) := by
  let Y : Binary := X^d-1
  have nz : Y≠0 := by simpa [Y] using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
  have hpow : (X^(2*d)-1:Binary)=Y*Y := by simpa [Y,pow_two] using odd_part_binary d 1
  rw [hpow]
  intro div
  have zz := mul_ne_zero nz nz
  have big := mul_ne_zero (X_ne_zero (R:=ZMod 2)) zz
  have rm := (le_rootMultiplicity_iff (a:=1) (n:=3) big).mpr (by simpa using div)
  rw [rootMultiplicity_mul big,rootMultiplicity_mul zz,rootMultiplicity_eq_zero
    (p:=X) (x:=1) (by simp [IsRoot.def])] at rm
  have tiny := odd_binary_root_one odd
  change rootMultiplicity 1 Y≤1 at tiny
  omega

#print axioms no_binary_double_zero
#print axioms no_binary_triple_one
end
end CunninghamChain.JonesFactorCounting
