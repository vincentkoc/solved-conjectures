import FormalConjectures.Wikipedia.KeithNumber

/-! # The delayed recurrence for the digits in an original Keith window -/

namespace KeithNumber.DecimalCounts

def window (w : List ℕ) (i : ℕ) := (keithWindowStep^[i]) w

def term (w : List ℕ) (i : ℕ) := (window w i).getD 0 0

theorem window_length (w : List ℕ) (pos : w ≠ []) (i : ℕ) :
    (window w i).length = w.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have nonempty : window w i ≠ [] := by
      intro h
      rw [h] at ih
      exact pos (List.length_eq_zero_iff.mp ih.symm)
    simpa only [window,Function.iterate_succ_apply'] using (keithWindowStep_length nonempty).trans ih

theorem term_shift (w : List ℕ) (i j : ℕ) : term w (i+j) = term (window w i) j := by
  simp only [term,window,add_comm i j,Function.iterate_add_apply]

private theorem term_next (w : List ℕ) (j : ℕ) :
    term w (j+1) = term (keithWindowStep w) j := by
  simp only [term,window,Function.iterate_succ_apply]

theorem seed (w : List ℕ) {j : ℕ} (hj : j < w.length) : term w j = w.getD j 0 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih =>
    cases w with
    | nil => simp at hj
    | cons a t =>
      have jt : j < t.length := by simpa using hj
      rw [term_next,ih (keithWindowStep (a::t)) (by simp [keithWindowStep]; omega)]
      simp [keithWindowStep,List.getD_eq_getElem?_getD,List.getElem?_append_left jt]

theorem next_sum (w : List ℕ) (pos : w ≠ []) : term w w.length = w.sum := by
  cases w with
  | nil => contradiction
  | cons a t =>
    rw [List.length_cons,term_next,seed _ (by simp [keithWindowStep])]
    simp [keithWindowStep,List.getD_eq_getElem?_getD]

theorem term_sum (w : List ℕ) (pos : w ≠ []) (i : ℕ) :
    term w (i+w.length) = (window w i).sum := by
  have ln := window_length w pos i
  have nz : window w i ≠ [] := by
    intro n
    rw [n] at ln
    exact pos (List.length_eq_zero_iff.mp ln.symm)
  rw [term_shift,←ln,next_sum _ nz]

theorem delayed (w : List ℕ) (pos : w ≠ []) (i : ℕ) :
    term w (i+w.length+1)+term w i = 2*term w (i+w.length) := by
  rw [show i+w.length+1=i+1+w.length by omega,term_sum _ pos,term_sum _ pos]
  rw [show window w (i+1)=keithWindowStep (window w i) by simp only [window,Function.iterate_succ_apply']]
  change (keithWindowStep (window w i)).sum + (window w i).getD 0 0 = 2*(window w i).sum
  cases window w i with
  | nil => simp [keithWindowStep]
  | cons a t => simp [keithWindowStep,List.getD_cons_zero]; omega

theorem original_hit {N : ℕ} (h : IsKeithNumber N) :
    let w := (Nat.digits 10 N).reverse
    ∃ i : ℕ, term w (i+w.length) = N := by
  obtain ⟨_,lb,m,mp,hit⟩ := h
  let w := (Nat.digits 10 N).reverse
  have nz : w ≠ [] := by
    simpa [w] using (Nat.digits_ne_nil_iff_ne_zero.mpr (show N ≠ 0 by omega) : Nat.digits 10 N ≠ [])
  cases m with
  | zero => omega
  | succ i =>
    refine ⟨i,?_⟩
    rw [term_sum _ nz]
    rw [Function.iterate_succ_apply'] at hit
    simpa [keithWindowStep,window,w] using hit

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.window_length
#print axioms KeithNumber.DecimalCounts.term_shift
#print axioms KeithNumber.DecimalCounts.seed
#print axioms KeithNumber.DecimalCounts.next_sum
#print axioms KeithNumber.DecimalCounts.term_sum
#print axioms KeithNumber.DecimalCounts.delayed
#print axioms KeithNumber.DecimalCounts.original_hit
