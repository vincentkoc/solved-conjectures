import Erdos478CosetExponentialStake

/-! A finite history of root counts. Stakes for the next observation can use
all earlier counts. On first crossing a threshold the stopped rule skips
every later observation. -/

namespace Erdos478.StoppedGaps
noncomputable section
open scoped Classical

abbrev History := ℕ → ℕ
abbrev Stakes := ℕ → History → ℝ

def predictable (z : Stakes) : Prop :=
  ∀ k x y, (∀ i < k, x i=y i) → z k x=z k y

def legal (z : Stakes) : Prop := ∀ k x, 0 ≤ z k x ∧ z k x ≤ 1

def wealth (z : Stakes) (x : History) : ℕ → ℝ
  | 0 => 1
  | n+1 => wealth z x n * ticket (z n x) (x n)

theorem wealth_nonnegative {z : Stakes} (h : legal z) (x : History) (n : ℕ) :
    0 ≤ wealth z x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (ticket_nonnegative (h n x).1 _)

theorem wealth_congr {z : Stakes} (pred : predictable z) (x y : History) (n : ℕ)
    (agree : ∀ i < n, x i=y i) : wealth z x n=wealth z y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old : ∀ i < n, x i=y i := fun i hi => agree i (by omega)
    simp only [wealth,ih old,pred n x y old,agree n (by omega)]

def crossed (B : ℝ) (z : Stakes) (x : History) (n : ℕ) : Prop :=
  ∃ k ≤ n, B ≤ wealth z x k

theorem crossed_congr {z : Stakes} (pred : predictable z) (B : ℝ) (x y : History) (n : ℕ)
    (agree : ∀ i < n, x i=y i) : crossed B z x n ↔ crossed B z y n := by
  unfold crossed
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [wealth_congr pred x y k (fun i hi => agree i (by omega))]

def stopped (B : ℝ) (z : Stakes) : Stakes := fun k x =>
  if crossed B z x k then 1 else z k x

theorem stopped_predictable {z : Stakes} (h : predictable z) (B : ℝ) :
    predictable (stopped B z) := by
  intro k x y agree
  simp only [stopped,crossed_congr h B x y k agree,h k x y agree]

theorem stopped_legal {z : Stakes} (h : legal z) (B : ℝ) : legal (stopped B z) := by
  intro k x
  unfold stopped
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · exact h k x

theorem before_first_crossing {z : Stakes} {B : ℝ} {x : History} (n : ℕ)
    (no : ∀ k < n, wealth z x k < B) : wealth (stopped B z) x n=wealth z x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev : ¬crossed B z x n := by
      rintro ⟨k,hk,hit⟩
      exact (no k (by omega)).not_ge hit
    simp only [wealth,stopped,if_neg prev,ih (fun k hk => no k (by omega))]

theorem after_first_crossing {z : Stakes} {B : ℝ} {x : History} (n : ℕ)
    (hit : crossed B z x n) : B ≤ wealth (stopped B z) x n := by
  induction n with
  | zero =>
    obtain ⟨k,hk,h⟩ := hit
    simpa only [Nat.le_zero.mp hk,wealth] using h
  | succ n ih =>
    by_cases prev : crossed B z x n
    · simpa only [wealth,stopped,if_pos prev,ticket_skip,mul_one] using ih prev
    · have no (k : ℕ) (hk : k<n+1) : wealth z x k<B :=
        lt_of_not_ge fun H => prev ⟨k,by omega,H⟩
      rw [before_first_crossing _ no]
      obtain ⟨k,hk,h⟩ := hit
      have last : k=n+1 := by
        by_contra he
        exact prev ⟨k,by omega,h⟩
      exact last ▸ h

#print axioms predictable
#print axioms legal
#print axioms wealth
#print axioms wealth_nonnegative
#print axioms wealth_congr
#print axioms crossed
#print axioms crossed_congr
#print axioms stopped
#print axioms stopped_predictable
#print axioms stopped_legal
#print axioms before_first_crossing
#print axioms after_first_crossing
end
end Erdos478.StoppedGaps
