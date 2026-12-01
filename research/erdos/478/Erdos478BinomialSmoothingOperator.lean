import Mathlib.Tactic

/-! The finite binomial expectation operator, by independent Bernoulli
steps. This form also acts on the random truncation level of a score. -/
namespace Erdos478.BinomialReadout
open Finset

noncomputable def trials (s : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,f => f 0
  | k+1,f => (1-s)*trials s k f+s*trials s k (fun j ↦ f (j+1))

theorem trials_const (s c : ℝ) (k : ℕ) : trials s k (fun _ ↦ c)=c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trials,ih];ring

theorem trials_add (s : ℝ) (k : ℕ) (f g : ℕ → ℝ) :
    trials s k (fun j ↦ f j+g j)=trials s k f+trials s k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [trials,ih];ring

theorem trials_mul (s c : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    trials s k (fun j ↦ c*f j)=c*trials s k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [trials,ih];ring

theorem trials_sub (s : ℝ) (k : ℕ) (f g : ℕ → ℝ) :
    trials s k (fun j ↦ f j-g j)=trials s k f-trials s k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [trials,ih];ring

theorem trials_mono {s : ℝ} (sp : 0≤s) (s1 : s≤1) (k : ℕ) (f g : ℕ → ℝ)
    (h : ∀ j,f j≤g j) : trials s k f≤trials s k g := by
  induction k generalizing f g with
  | zero => exact h 0
  | succ k ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h) (sub_nonneg.mpr s1))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun j ↦ h (j+1))) sp)

theorem trials_geom (s z : ℝ) (k : ℕ) : trials s k (fun j ↦ z^j)=(1-s+s*z)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trials,show (fun j : ℕ ↦ z^(j+1))=(fun j ↦ z*z^j) by funext j;exact pow_succ' _ _,trials_mul,ih,pow_succ]
    ring

theorem trials_sum {α : Type*} (s : ℝ) (k : ℕ) (T : Finset α) (f : α → ℕ → ℝ) :
    trials s k (fun j ↦ ∑ x∈T,f x j)=∑ x∈T,trials s k (f x) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [trials,ih,mul_sum,sum_add_distrib]

theorem trials_exchange (s t : ℝ) (b k : ℕ) (f : ℕ → ℕ → ℝ) :
    trials s b (fun h ↦ trials t k (f h))=trials t k (fun j ↦ trials s b (fun h ↦ f h j)) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    simp only [trials,trials_add,trials_mul]
    congr 1
    · rw [ih]
    · rw [ih (fun h j ↦ f (h+1) j)]

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.trials
#print axioms Erdos478.BinomialReadout.trials_const
#print axioms Erdos478.BinomialReadout.trials_add
#print axioms Erdos478.BinomialReadout.trials_mul
#print axioms Erdos478.BinomialReadout.trials_sub
#print axioms Erdos478.BinomialReadout.trials_mono
#print axioms Erdos478.BinomialReadout.trials_geom
#print axioms Erdos478.BinomialReadout.trials_sum
#print axioms Erdos478.BinomialReadout.trials_exchange
