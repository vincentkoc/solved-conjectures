import Green39CyclicGapTail

/-! # An interval template at prescribed confidence on the uniform slice -/

open Real Finset Green39CyclicGaps Green39CyclicGapTail Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39IntervalWindowCost

theorem finite {p k m : ℕ} [NeZero p] (kp : 1<k) (kn : k≤p) (mp : m<p) (c : ℝ)
    (budget : (p-1:ℝ)*(log k+c) ≤ (m:ℝ)*(k-1)) :
    chance (fun A : Finset (ZMod p) => A+interval p m≠univ) k ≤ exp (-c) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have np : 0<n := by omega
  have h := finite_gap_tail (m:=m) np (by omega) (by omega : j≤n)
  refine h.trans ?_
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have jr : 0<(j:ℝ)+1 := by positivity
  push_cast at budget
  have b : log ((j:ℝ)+1)+c ≤ (m:ℝ)*j/n := by
    apply (le_div_iff₀ nr).mpr
    nlinarith only [budget]
  calc
    _ ≤ ((j:ℝ)+1)*exp (-(log ((j:ℝ)+1)+c)) := by
      apply mul_le_mul_of_nonneg_left _ jr.le
      apply exp_le_exp.mpr
      rw [neg_mul, neg_div];exact neg_le_neg b
    _ = _ := by
      rw [neg_add,exp_add,exp_neg,exp_log jr];field_simp

#print axioms finite

end Green39IntervalWindowCost
