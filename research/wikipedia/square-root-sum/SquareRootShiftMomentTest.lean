import SquareRootShiftSign

/-! An integer test for the original two-sided comparison from the first unequal moment. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open RadicalSeparation

private theorem signed_coeff_pos (j : ℕ) : 0 < (-1:ℝ)^j * coeff (j+1) := by
  induction j with
  | zero => norm_num [coeff,falling]
  | succ j ih =>
    have pos : 0 < ((j:ℝ)+1-1/2)/((j:ℝ)+1+1) := by
      apply div_pos _ (by positivity)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [coeff_succ (j+1), pow_succ, Nat.cast_succ]
    calc
      0 < ((-1:ℝ)^j*coeff (j+1)) * (((j:ℝ)+1-1/2)/((j:ℝ)+1+1)) := mul_pos ih pos
      _ = _ := by ring

private theorem coeff_flag (r : ℕ) :
    (r=0 ∨ Odd r → 0<coeff r) ∧ (¬(r=0 ∨ Odd r) → coeff r<0) := by
  cases r with
  | zero => norm_num [coeff,falling]
  | succ j =>
    have h := signed_coeff_pos j
    rcases Nat.even_or_odd j with ev | od
    · rw [ev.neg_one_pow, one_mul] at h
      have next : Odd (j+1) := Nat.odd_add_one.mpr ((Nat.not_odd_iff_even).mpr ev)
      exact ⟨fun _ => h,fun bad => (bad (Or.inr next)).elim⟩
    · rw [od.neg_one_pow, neg_one_mul,neg_pos] at h
      have next : ¬ Odd (j+1) := fun odd => (Nat.odd_add_one.mp odd) od
      exact ⟨fun flag => (flag.elim (Nat.succ_ne_zero j) next).elim,fun _ => h⟩

theorem moment_test {a b : List ℕ} {T H r : ℕ} (hT : 0<T)
    (width : ∀ m ∈ a++b, m≤H) (lower : ∀ j<r, moment a j=moment b j)
    (diff : moment a r≠moment b r) (height : 2*(a.length+b.length)*H^(r+1) ≤ T) :
    squareRootSumTwoSided (translate T a) (translate T b) =
      decide (if r=0 ∨ Odd r then moment a r ≤ moment b r else moment b r ≤ moment a r) := by
  classical
  have eq := (translated_sign_gap hT width lower diff height).1
  change decide (rootSum (translate T a) ≤ rootSum (translate T b)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← not_lt,eq,lead]
  by_cases hr : r=0 ∨ Odd r
  · rw [if_pos hr, mul_pos_iff_of_pos_left ((coeff_flag r).1 hr),not_lt, sub_nonpos]
    exact_mod_cast Iff.rfl
  · have hn := (coeff_flag r).2 hr
    have e : (0 < coeff r * ((moment a r:ℝ)-moment b r)) ↔ (moment a r : ℝ)-moment b r < 0 := by
      rw [mul_pos_iff]; simp [hn,hn.not_gt]
    rw [if_neg hr,e,not_lt,sub_nonneg]
    exact_mod_cast Iff.rfl

#print axioms PolyTime.RadicalShift.moment_test

end PolyTime.RadicalShift
