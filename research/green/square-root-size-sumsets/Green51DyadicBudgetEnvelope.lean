import Green51BirthdayFiniteDimension

/-! # A uniform explicit logarithmic cost for all cardinality budgets -/

open scoped Pointwise

open Finset
namespace Green51BirthdayFlatBound
open scoped Classical

theorem cutoff_log {n Q : ℕ} (hn : 0<n) (hq : 0<Q) :
    flat_cutoff Q n ≤ 2*(Nat.log 2 n+Nat.log 2 Q+4) := by
  let L := Nat.log 2 n
  let J := Nat.log 2 Q
  have pn : n<2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have pq : Q<2^(J+1) := Nat.lt_pow_succ_log_self (by decide) _
  have mult : Q*n < 2^(J+1)*2^(L+1) := Nat.mul_lt_mul_of_lt_of_le pq pn.le (by positivity)
  have lo : 2*(Q*n)+1≤4*(Q*n) := by have := Nat.mul_pos hq hn;omega
  have bnd : 2*(Q*n)+1<2^(L+J+4) := calc
    _ ≤ 4*(Q*n) := lo
    _ < 4*(2^(J+1)*2^(L+1)) := by omega
    _ = _ := by simp only [pow_add];ring
  have head := Nat.log_lt_of_lt_pow (by omega : 2*(Q*n)+1≠0) bnd
  change 2*(Nat.log 2 (2*(Q*n)+1)+1)≤2*(L+J+4)
  omega

def overhead (n : ℕ) := 4*Nat.log 2 n+4*Nat.log 2 (Nat.log 2 n+1)+35

theorem finite_dimension {n e : ℕ} (hn : 0<n) (he : e≤n) :
    Green51.guaranteedMaxCosetDim n ((2:ℝ)^e/2^n) ≤ (2*e-n)+overhead n := by
  let L := Nat.log 2 n
  let Q := L+1
  let k := flat_cutoff Q n
  have hq : 0<Q := by dsimp [Q];omega
  have cut : k≤2*(L+Nat.log 2 Q+4) := cutoff_log hn hq
  have small := Nat.log_lt_self 2 hq.ne'
  have pay : k+1 < 10*Q := by dsimp [Q] at *;omega
  have div : (k+1)/Q≤9 := by have := (Nat.div_lt_iff_lt_mul hq).2 pay;omega
  have bound := all_cardinality_budgets (n:=n) (e:=e) hq he
  change _ ≤ (2*e-n)+k+(k+8+(k+1)/Q)+2 at bound
  change _ ≤ (2*e-n)+(4*L+4*Nat.log 2 Q+35)
  omega

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.cutoff_log
#print axioms Green51BirthdayFlatBound.overhead
#print axioms Green51BirthdayFlatBound.finite_dimension
