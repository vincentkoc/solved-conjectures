import Green53SectionWordProbability
import Green53LogRadiusEstimates

/-! # The entropy cost at the logarithmic codimension budget -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical

theorem section_exceptions {K n d s : ℕ} (hs : 3≤ s) (room : d+1≤codimension_budget K s)
    (entropy : 2*(K*(2+(d*d+s*(s+1)*2^(d-s))))≤n) :
    fail_share K n (fun b => word_coverage b d s)≤(1/2:ℝ)^(n/2) := by
  have prob := word_rate K n d s hs
  have h := pow_le_pow_left₀ (by positivity : 0≤(2:ℝ)^d*(((s:ℝ)+1)/2^s)^K) (budget_phase hs room) n
  apply (prob.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans
  have power (a k : ℕ) : ((4:ℝ)*2^a)^k=2^(k*(2+a)) := by
    rw [Nat.mul_comm k (2+a),pow_mul,pow_add]; norm_num
  have coef : ((4:ℝ)*2^(d*d+s*(s+1)*2^(d-s)))^K=2^(K*(2+(d*d+s*(s+1)*2^(d-s)))) := power _ _
  rw [coef,div_pow,one_pow,div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem adjacent_exponential (s : ℕ) : s*(s+1)≤2*2^s := by
  have h (j : ℕ) (hj : 2≤j) : j*(j+1)≤2*2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; nlinarith only [ih,Nat.mul_le_mul_right (j+1) hj]
  by_cases hs : 2≤ s
  · exact h s hs
  · interval_cases s <;> decide

theorem table_entropy {K d s : ℕ} (hk : 2≤K) (hs : 3≤ s) (room : d≤codimension_budget K s) :
    s*(s+1)*2^(d-s)≤2*2^((K-1)*s) := by
  by_cases sd : s≤d
  · obtain ⟨lt,pow⟩ := bit_length_bounds hs
    have exponent : 2*bit_length s+(d-s)≤(K-1)*s := by
      have r : d+K*bit_length s≤K*s := by
        have e : s-bit_length s+bit_length s=s := Nat.sub_add_cancel lt.le
        calc
          d+K*bit_length s≤K*(s-bit_length s)+K*bit_length s := Nat.add_le_add_right room _
          _ = K*s := by rw [←Nat.mul_add,e]
      have kb := Nat.mul_le_mul_right (bit_length s) hk
      have ks : (K-1)*s+s=K*s := by rw [←Nat.succ_mul,show (K-1).succ=K by omega]
      omega
    have b := Nat.mul_le_mul (show s≤2^(bit_length s) by omega) pow
    rw [←pow_two,←pow_mul,Nat.mul_comm (bit_length s)] at b
    have m := Nat.mul_le_mul_right (2^(d-s)) b
    rw [←pow_add] at m
    exact m.trans ((Nat.pow_le_pow_right (by decide : 0<2) exponent).trans (by omega))
  · have z : d-s=0 := by omega
    rw [z,pow_zero,Nat.mul_one]
    have e : s≤(K-1)*s := Nat.le_mul_of_pos_left _ (by omega)
    exact (adjacent_exponential s).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) e))

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.section_exceptions
#print axioms Green53SectionMaskCodimension.adjacent_exponential
#print axioms Green53SectionMaskCodimension.table_entropy
