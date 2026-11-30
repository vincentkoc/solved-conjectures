import FormalConjectures.Wikipedia.MaximalPrimeGap

/-! The maximal gap changes immediately to the right of its starting record prime. -/
namespace MaximalPrimeGap.RecordInterpolation
open Finset

noncomputable abbrev p (n : ℕ) := Nat.nth Nat.Prime n
noncomputable def runningMax (n : ℕ) := (range n).sup primeGap

theorem prefix_succ (n : ℕ) : runningMax (n+1) = max (runningMax n) (primeGap n) := by
  simp [runningMax,range_add_one,max_comm]

theorem left_value (n : ℕ) : sup_primeGap (p n : ℝ) = runningMax n := by
  simp [sup_primeGap,p,runningMax]

theorem after_value (n : ℕ) : sup_primeGap ((p n : ℝ)+1) = runningMax (n+1) := by
  have h : Nat.primeCounting' (p n+1) = n+1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  rw [sup_primeGap,show (p n:ℝ)+1=((p n+1:ℕ):ℝ) by push_cast; rfl,Nat.ceil_natCast,h]
  rfl

theorem prefix_le_record {n : ℕ} (hn : IsMaximalPrimeGapIndex n) : runningMax n ≤ primeGap n :=
  Finset.sup_le (fun i hi => (hn i (mem_range.mp hi)).le)

theorem right_value {n : ℕ} (hn : IsMaximalPrimeGapIndex n) :
    sup_primeGap ((p n : ℝ)+1) = primeGap n := by
  rw [after_value,prefix_succ,max_eq_right (prefix_le_record hn)]

theorem no_record_jump {n : ℕ} (hn : ¬ IsMaximalPrimeGapIndex n) : runningMax (n+1) = runningMax n := by
  classical
  change ¬ ∀ i, i<n → primeGap i < primeGap n at hn
  push Not at hn
  obtain ⟨i,hi,hg⟩ := hn
  exact (prefix_succ _).trans (max_eq_left (hg.trans (le_sup (mem_range.mpr hi))))

theorem plateau {i j : ℕ} (hi : IsMaximalPrimeGapIndex i) (hij : i<j)
    (h : ∀ k, i<k → k<j → ¬ IsMaximalPrimeGapIndex k) : runningMax j = primeGap i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i≤j by omega).eq_or_lt with e|e
    · subst j
      rw [prefix_succ,max_eq_right (prefix_le_record hi)]
    · rw [no_record_jump (h j e (by omega)), ih e (fun k h₁ h₂ => h k h₁ (by omega))]

#print axioms MaximalPrimeGap.RecordInterpolation.left_value
#print axioms MaximalPrimeGap.RecordInterpolation.right_value
#print axioms MaximalPrimeGap.RecordInterpolation.plateau
end MaximalPrimeGap.RecordInterpolation
