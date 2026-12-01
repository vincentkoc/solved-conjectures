import Green51CubicTraceKernel
import Green51VanishingCubicRows

/-! # A sharp lower bound allowing all univariate polynomials through degree three -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical

namespace Green51CubicOmissions

theorem power_allowance {m k p : ℕ} (small : p ≤ k) (budget : k ≤ m) :
    2^(2*m-k)+(k-p)*(2^m-1) ≤ 2^(2*m-p) := by
  have n := (Nat.lt_two_pow_self (n := k-p))
  have scale : 2^m-1 ≤ 2^(2*m-k) :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega))
  rw [show 2*m-p=(2*m-k)+(k-p) by omega,pow_add]
  calc _ ≤ 2^(2*m-k)+(k-p)*2^(2*m-k) := Nat.add_le_add_left (Nat.mul_le_mul_left _ scale) _
       _ = 2^(2*m-k)*((k-p)+1) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ n

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {I : Type*} [Fintype I]

theorem degree_lower (u b a z : I → K) (odd : Algebra.trace F K 1=1) {m : ℕ} (dim : Module.finrank F K=m)
    (start : 1 ≤ Fintype.card I) (budget : Fintype.card I ≤ m) :
    2^(2*m-Fintype.card I) ≤ (missed (fun i => cubic (u i) (b i) (a i) (z i))).card + 2^(m-1) := by
  classical
  let P := {i : I // u i ≠ 0}
  let M := missed (fun i : P => cubic (u i.val) (b i.val) (a i.val) (z i.val))
  let A := missed (fun i : I => cubic (u i) (b i) (a i) (z i))
  let k := Fintype.card I
  let p := Fintype.card P
  have order : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
  have split := split_affine u b a z
  change M.card ≤ A.card+(k-p)*(Fintype.card K-1) at split
  rw [order] at split
  have pk : p ≤ k := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change 2^(2*m-k) ≤ A.card+2^(m-1)
  cases isEmpty_or_nonempty P with
  | inr ne =>
    letI := ne
    have lower := genuine_lower (fun i : P => u i.val) (fun i : P => b i.val) (fun i : P => a i.val)
      (fun i : P => z i.val) (fun i => i.property) odd dim
    change 2^(2*m-p) ≤ M.card+2^(m-1) at lower
    have available := power_allowance pk budget
    omega
  | inl no =>
    letI := no
    have pp : p=0 := Fintype.card_eq_zero
    have count : M.card=(2^m-1)*2^m := by
      rw [←order];exact empty_genuine _
    rw [count,pp,Nat.sub_zero] at split
    have hm : 0 < m := by omega
    have step : 2^m=2*2^(m-1) := by
      nth_rw 1 [show m=m-1+1 by omega];rw [pow_succ,mul_comm]
    have msmall : m ≤ 2^(m-1) := by have h := (Nat.lt_two_pow_self (n := m-1));omega
    have bound : k*(2^m-1) ≤ 2^(m-1)*(2^m-1) := Nat.mul_le_mul_right _ (budget.trans msmall)
    have max1 : 2^(2*m-k) ≤ 2^m*2^(m-1) := by
      rw [←pow_add];exact Nat.pow_le_pow_right (show 0 < 2 by decide) (by omega)
    have plus : (2^m-1)+1 = 2^m := Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) m))
    have twice : (2^m-1)*2^m = (2^m-1)*2^(m-1)+2^(m-1)*(2^m-1) := by
      conv_lhs => rhs;rw [step]
      ring
    have whole : 2^m*2^(m-1) = (2^m-1)*2^(m-1)+2^(m-1) := by
      conv_lhs => lhs;rw [←plus]
      ring
    omega

end Green51CubicOmissions

#print axioms Green51CubicOmissions.power_allowance
#print axioms Green51CubicOmissions.degree_lower
