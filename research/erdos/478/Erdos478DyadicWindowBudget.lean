import Erdos478ValuationLogBudget

/-! # Summing the cost over dyadic spans at a fixed prime cutoff -/
namespace Erdos478.PrimeSpacing
open Real Finset
open scoped Classical
noncomputable section

def binSum (p X : ℕ) : ℝ := ∑ j∈range (Nat.log 2 X+1), weight p (2^j)

theorem member_weight {p H X : ℕ} (h : H≤X) :
    weight p (2^Nat.log 2 H) ≤ binSum p X := by
  apply single_le_sum (fun j _ => weight_nonneg p (2^j))
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))

private theorem bins_log (B : Finset ℕ) {X : ℕ} (hx : 0<X) :
    ∑ p∈B, binSum p X*log p ≤ (Nat.log 2 X+1:ℕ)*(48*log (4*(X:ℝ)+2)) := by
  simp only [binSum,sum_mul]
  rw [sum_comm]
  calc
    _≤∑ _j∈range (Nat.log 2 X+1),48*log (4*(X:ℝ)+2) := by
      apply sum_le_sum
      intro j hj
      have h := Nat.pow_le_of_le_log hx.ne' (Nat.le_of_lt_succ (mem_range.mp hj) : j≤Nat.log 2 X)
      have h' : ((2^j:ℕ):ℝ)≤X := by exact_mod_cast h
      apply (bin_budget B (pow_pos (by decide : 0<2) j)).trans
      gcongr
    _=_ := by simp

theorem all_bins_budget (B : Finset ℕ) {X : ℕ} (hx : 2≤X) :
    ∑ p∈B, binSum p X*log p ≤ (384/log 2)*(log X)^2 := by
  have x : (2:ℝ)≤X := by exact_mod_cast hx
  have l := Real.log_le_log (by norm_num : (0:ℝ)<2) x
  have lpos : 0<log (2:ℝ) := log_pos (by norm_num)
  have pow : ((2:ℝ)^(Nat.log 2 X))≤X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0)
  have lp := log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 X) pow
  rw [log_pow] at lp
  have j : ((Nat.log 2 X+1:ℕ):ℝ)≤2*log X/log 2 := by
    rw [le_div_iff₀ lpos,Nat.cast_add,Nat.cast_one];linarith
  have x3 : (2:ℝ)^3≤(X:ℝ)^3 := pow_le_pow_left₀ (by norm_num) x 3
  have xx : 4*(X:ℝ)+2≤(X:ℝ)^4 := by nlinarith only [x,mul_le_mul_of_nonneg_right x3 (by positivity : (0:ℝ)≤X)]
  have big := log_le_log (by positivity : 0<4*(X:ℝ)+2) xx
  rw [log_pow] at big
  norm_num only [Nat.cast_ofNat] at big
  apply (bins_log B (by omega : 0<X)).trans
  calc
    _≤(2*log X/log 2)*(48*(4*log X)) := by
      exact mul_le_mul j (mul_le_mul_of_nonneg_left big (by norm_num))
        (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
        (div_nonneg (mul_nonneg (by norm_num) (lpos.le.trans l)) lpos.le)
    _=_ := by ring

#print axioms binSum
#print axioms member_weight
#print axioms all_bins_budget
end
end Erdos478.PrimeSpacing
