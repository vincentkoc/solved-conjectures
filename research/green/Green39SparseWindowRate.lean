import Green39MaskSamplingInequality

/-! # Exponential lower bound for a sparse-window witness -/

open Real Finset Green39MaskSamplingInequality Green39SparseWindowQuota
open Green39IndependentSliceProbability
open scoped Topology

namespace Green39SparseWindowRate

theorem choices (L r : ℕ) {s : ℝ} (sp : 0 ≤ s)
    (abundant : exp 1*(r:ℝ) ≤ ((L+1-r:ℕ):ℝ)*s) :
    exp (r:ℝ) ≤ (L.choose r:ℝ)*s^r := by
  have hp : 0 < (r.factorial:ℝ) := by exact_mod_cast r.factorial_pos
  apply (mul_le_mul_iff_right₀ hp).mp
  have fac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast r.factorial_le_pow
  have lower := (div_le_iff₀ hp).mp (Nat.pow_le_choose (α:=ℝ) r L)
  have norm : exp (r:ℝ)=(exp 1)^r := by rw [←exp_nat_mul,mul_one]
  calc
    (r.factorial:ℝ)*exp (r:ℝ) ≤ (r:ℝ)^r*(exp 1)^r := by rw [norm];gcongr
    _ = (exp 1*(r:ℝ))^r := by rw [mul_pow,mul_comm]
    _ ≤ (((L+1-r:ℕ):ℝ)*s)^r := pow_le_pow_left₀ (by positivity) abundant r
    _ ≤ ((L.choose r:ℝ)*r.factorial)*s^r := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right lower (pow_nonneg sp r)
    _ = _ := by ring

theorem vacancy (l r : ℕ) {s t : ℝ} (sp : 0 ≤ s) (tp : 0 < t) (norm : s+t=1) :
    exp (-((l:ℝ)*s/t)) ≤ t^(l-r) := by
  have t1 : t ≤ 1 := by linarith
  have low := one_sub_inv_le_log_of_pos tp
  have eq : 1-t⁻¹= -(s/t) := by field_simp;linarith
  rw [eq] at low
  have h : -((l:ℝ)*s/t) ≤ (l:ℝ)*log t := by
    have q := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg l)
    linarith only [show -((l:ℝ)*s/t)=(l:ℝ)*(-(s/t)) by ring,q]
  refine ((exp_le_exp.mpr h).trans_eq ?_).trans (pow_le_pow_of_le_one tp.le t1 (Nat.sub_le ..))
  rw [exp_nat_mul,exp_log tp]

theorem witness (l L r : ℕ) {s t : ℝ} (sp : 0 ≤ s) (tp : 0 < t) (norm : s+t=1)
    (abundant : exp 1*(r:ℝ) ≤ ((L+1-r:ℕ):ℝ)*s) :
    exp ((r:ℝ)-l*s/t) ≤ (L.choose r:ℝ)*s^r*t^(l-r) := by
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul (choices L r sp abundant) (vacancy l r sp tp norm) (exp_pos _).le (by positivity)

theorem cyclic {p m k r B : ℕ} [Fact p.Prime] (short : m ≤ p) (kp : 0 < k) (rp : 0 < r)
    {s t η : ℝ} (sp : 0 < s) (tp : 0 < t) (norm : s+t=1) (mean : (p:ℝ)*s=k)
    (fit : k ≤ p) (ep : η ≤ 1)
    (abundant : exp 1*(r:ℝ) ≤ ((m+k-1-2*r*B*(2*k)+1-r:ℕ):ℝ)*s)
    (low : η ≤ exp ((r:ℝ)-((m+k-1:ℕ):ℝ)*s/t)) :
    chance (anyArc (p:=p) m (B*k)) k ≤
      (p:ℝ)*(2:ℝ)^(m/k+2)*((p:ℝ)+1)*exp (-((p/(m+k-1):ℕ):ℝ)*η) := by
  have localP := one_direction (p:=p) short kp rp sp tp norm mean fit ep (low.trans (witness _ _ _ sp.le tp norm abundant))
  exact (adaptive (p:=p) (m:=m) (b:=B*k) (k:=k)).trans
    ((mul_le_mul_of_nonneg_left localP (Nat.cast_nonneg _)).trans_eq (by ring))

#print axioms choices
#print axioms vacancy
#print axioms witness
#print axioms cyclic

end Green39SparseWindowRate
