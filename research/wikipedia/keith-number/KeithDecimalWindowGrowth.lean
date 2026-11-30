import KeithDecimalRecurrence

/-! # Growth over one block of an original Keith window -/

namespace KeithNumber.DecimalCounts

theorem sum_mono (w : List ℕ) : Monotone (fun i ↦ (window w i).sum) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [show window w (i+1)=keithWindowStep (window w i) by simp only [window,Function.iterate_succ_apply']]
  simp [keithWindowStep]

theorem sum_upper (w : List ℕ) (i : ℕ) : (window w i).sum ≤ 2^i*w.sum := by
  induction i with
  | zero => simp [window]
  | succ i ih =>
    rw [show window w (i+1)=keithWindowStep (window w i) by simp only [window,Function.iterate_succ_apply']]
    have tail : (window w i).tail.sum ≤ (window w i).sum := by cases window w i <;> simp
    simp only [keithWindowStep,List.sum_append,List.sum_singleton,pow_succ]
    nlinarith only [ih,tail]

private theorem spread (i : ℕ) (t u : List ℕ) (limit : i ≤ t.length) :
    2^i*u.sum ≤ (window (t++u) i).sum := by
  induction i generalizing t u with
  | zero =>
    simp [window]
  | succ i ih =>
    cases t with
    | nil => simp at limit
    | cons a t =>
      have step : keithWindowStep ((a::t)++u) = t++(u++[((a::t)++u).sum]) := by
        simp [keithWindowStep,List.append_assoc]
      change _ ≤ ((keithWindowStep^[i+1]) ((a::t)++u)).sum
      rw [Function.iterate_succ_apply,step]
      have core := ih t (u++[((a::t)++u).sum]) (by simpa using limit)
      change _ ≤ (window (t++(u++[((a::t)++u).sum])) i).sum
      apply le_trans _ core
      have grows : 2*u.sum ≤ (u++[((a::t)++u).sum]).sum := by
        simp only [List.sum_append,List.sum_cons]
        omega
      rw [pow_succ,mul_assoc]
      exact Nat.mul_le_mul_left _ grows

theorem sum_block (w : List ℕ) {j : ℕ} (jp : 0<j) (bound : j≤w.length) :
    2^(j-1)*w.sum ≤ (window w j).sum := by
  cases w with
  | nil => simp at bound; omega
  | cons a t =>
    cases j with
    | zero => omega
    | succ j =>
      have lim : j ≤ t.length := by simpa using bound
      have h := spread j t [(a::t).sum] lim
      simpa only [Nat.add_sub_cancel,List.sum_singleton,window,Function.iterate_succ_apply,
        keithWindowStep,List.tail_cons] using h

theorem sum_block_from (w : List ℕ) (nz : w≠[]) (i : ℕ) {j : ℕ} (jp : 0<j)
    (bound : j≤w.length) : 2^(j-1)*(window w i).sum ≤ (window w (i+j)).sum := by
  have h := sum_block (window w i) jp ((window_length w nz i).symm ▸ bound)
  simpa only [window,add_comm i j,Function.iterate_add_apply] using h

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.sum_mono
#print axioms KeithNumber.DecimalCounts.sum_upper
#print axioms KeithNumber.DecimalCounts.sum_block
#print axioms KeithNumber.DecimalCounts.sum_block_from
