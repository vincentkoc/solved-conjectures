import Mathlib

/-! # The exponential gain from removing a tail at every cyclic end -/

open Real

namespace Green39ErosionProbabilityGain

theorem gain {q s : ℝ} (qp : 0 < q) (sp : 0 < s) (sq : s+q=1) {t k r m : ℕ}
    (room : t+r*(k-1) ≤ m) (cost : 1/2 ≤ s*((k-1:ℕ):ℝ)) :
    q^m*((r:ℝ)+1)^2/16 ≤ q^t := by
  have q1 : q ≤ 1 := by linarith only [sp,sq]
  have expCap : q ≤ exp (-s) := by linarith only [add_one_le_exp (-s),sq]
  have core := (pow_le_pow_of_le_one qp.le q1 room).trans_eq (pow_add q t (r*(k-1)))
  have bound := pow_le_pow_left₀ qp.le expCap (r*(k-1))
  rw [←exp_nat_mul,Nat.cast_mul] at bound
  have rat : (r:ℝ)*((k-1:ℕ):ℝ)*(-s)≤-((r:ℝ)/2) := by
    nlinarith only [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg r)]
  have shrink := core.trans (mul_le_mul_of_nonneg_left (bound.trans (exp_le_exp.mpr rat)) (pow_nonneg qp.le t))
  have undo : q^m*exp ((r:ℝ)/2) ≤ q^t := by
    rw [exp_neg] at shrink
    exact (le_div_iff₀ (exp_pos _)).mp (by simpa only [div_eq_mul_inv] using shrink)
  have taylor := add_one_le_exp ((r:ℝ)/4)
  have sqr := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)/4+1) taylor 2
  rw [←exp_nat_mul] at sqr
  rw [show ((2:ℕ):ℝ)*((r:ℝ)/4)=(r:ℝ)/2 by push_cast;ring] at sqr
  have amp : ((r:ℝ)+1)^2/16 ≤ exp ((r:ℝ)/2) := by
    apply le_trans _ sqr
    nlinarith only [Nat.cast_nonneg (α:=ℝ) r]
  calc
    _ = q^m*(((r:ℝ)+1)^2/16) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left amp (pow_nonneg qp.le m)).trans undo

theorem rate {p t k m r : ℕ} {q s : ℝ} (qp : 0 < q) (sp : 0 < s) (sq : s+q=1)
    (room : t+r*(k-1) ≤ m) (cost : 1/2 ≤ s*((k-1:ℕ):ℝ)) :
    (p:ℝ)*s*q^m*((r:ℝ)+1)/48 ≤ (p:ℝ)*s*q^t/(3*((r:ℝ)+1)) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left (gain qp sp sq room cost) (show 0 ≤ (p:ℝ)*s by positivity)
  nlinarith only [h]

#print axioms gain
#print axioms rate

end Green39ErosionProbabilityGain
