import Green53GrowingRadiusQuotients

/-! # Binary logarithm and the finite exceptional probability -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53GrowingRadiusCodimension
open scoped Classical

def bit_length (s : ℕ) := Nat.log 2 s+1
def codimension_budget (K s : ℕ) := K*(s-bit_length s)

theorem bit_length_bounds {s : ℕ} (hs : 3≤ s) : bit_length s< s ∧ s+1≤2^(bit_length s) := by
  have grow (j : ℕ) (hj : 3≤j) : j+1<2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have prev : s<2^(s-1) := by
    by_cases h : s=3
    · subst s; decide
    · have z := grow (s-1) (by omega)
      omega
  have le := Nat.log_lt_of_lt_pow (by omega : s≠0) prev
  exact ⟨by unfold bit_length; omega,Nat.lt_pow_succ_log_self (by decide) s⟩

theorem budget_pos {K s : ℕ} (hk : 0<K) (hs : 3≤ s) : 0<codimension_budget K s :=
  Nat.mul_pos hk (Nat.sub_pos_of_lt (bit_length_bounds hs).1)

theorem budget_phase {K s d : ℕ} (hs : 3≤ s) (room : d+1≤codimension_budget K s) :
    (2:ℝ)^d*(((s:ℝ)+1)/2^s)^K≤1/2 := by
  obtain ⟨bl,high⟩ := bit_length_bounds hs
  have num : (2:ℕ)^(d+1)*(s+1)^K≤(2^s)^K := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) room) (Nat.pow_le_pow_left high K)
    apply h.trans_eq
    unfold codimension_budget
    rw [←pow_mul,←pow_add,←pow_mul]
    congr 1
    have e : (s-bit_length s)+bit_length s=s := Nat.sub_add_cancel bl.le
    calc
      K*(s-bit_length s)+bit_length s*K=K*((s-bit_length s)+bit_length s) := by ring
      _ = s*K := by rw [e,Nat.mul_comm]
  have rc : (2:ℝ)^(d+1)*((s:ℝ)+1)^K≤(2^s)^K := by exact_mod_cast num
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  rw [pow_succ] at rc
  linarith only [rc]

theorem finite_exceptions {K n d s : ℕ} (hs : 3≤ s) (room : d+1≤codimension_budget K s)
    (entropy : 2*(K*(2+2^d))≤n) :
    fail_share K n (fun b => dense_alphabet b d s)≤(1/2:ℝ)^(n/2) := by
  have prob := alphabet_rate K n d s
  have h := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^d*(((s:ℝ)+1)/2^s)^K) (budget_phase hs room) n
  apply (prob.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
  have coef : ((4:ℝ)*2^(2^d))^K=2^(K*(2+2^d)) := by rw [Nat.mul_comm,pow_mul,pow_add]; norm_num
  rw [coef,div_pow,one_pow,div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.bit_length
#print axioms Green53GrowingRadiusCodimension.codimension_budget
#print axioms Green53GrowingRadiusCodimension.bit_length_bounds
#print axioms Green53GrowingRadiusCodimension.budget_pos
#print axioms Green53GrowingRadiusCodimension.budget_phase
#print axioms Green53GrowingRadiusCodimension.finite_exceptions
