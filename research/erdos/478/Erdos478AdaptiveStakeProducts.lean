import Erdos478StoppedGapProducts

/-! A predictable binary rule may skip observations. The exponent in a
prefix bound accrues only at the lengths that the rule has selected. -/

namespace Erdos478.StoppedGaps
open GapTail
noncomputable section

abbrev Selection := ℕ → History → Bool

def selectedOnPast (q : Selection) : Prop :=
  ∀ k x y, (∀ i < k, x i=y i) → q k x=q k y

def selectedStake (q : Selection) (t : ℝ) : Stakes := fun n x =>
  if q n x then Real.exp (-t) else 1

def selectedNumber (q : Selection) (x : History) : ℕ → ℕ
  | 0 => 0
  | n+1 => selectedNumber q x n + if q n x then 1 else 0

def selectedTotal (q : Selection) (x : History) : ℕ → ℕ
  | 0 => 0
  | n+1 => selectedTotal q x n + if q n x then x n else 0

theorem selected_predictable {q : Selection} (h : selectedOnPast q) (t : ℝ) :
    predictable (selectedStake q t) := by
  intro n x y agree
  simp only [selectedStake,h n x y agree]

theorem selected_legal (q : Selection) {t : ℝ} (ht : 0≤t) : legal (selectedStake q t) := by
  intro n x
  unfold selectedStake
  split_ifs
  · exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem ticket_exp (t : ℝ) (k : ℕ) :
    ticket (Real.exp (-t)) k = Real.exp (-t*(k:ℝ)-Real.log (base (Real.exp (-t)))) := by
  rw [Real.exp_sub,Real.exp_log (base_positive _),mul_comm (-t),Real.exp_nat_mul]
  rfl

theorem selected_wealth (q : Selection) (t : ℝ) (x : History) (n : ℕ) :
    wealth (selectedStake q t) x n =
      Real.exp (-t*(selectedTotal q x n:ℝ)-Real.log (base (Real.exp (-t)))*(selectedNumber q x n:ℝ)) := by
  induction n with
  | zero => simp [wealth,selectedTotal,selectedNumber]
  | succ n ih =>
    cases h : q n x with
    | false => simp [wealth,selectedStake,selectedTotal,selectedNumber,h,ih,ticket_skip]
    | true =>
      simp only [wealth,selectedStake,selectedTotal,selectedNumber,h,if_true,Nat.cast_add,Nat.cast_one]
      rw [ih,ticket_exp,←Real.exp_add]
      congr 1
      ring

def tiltRate (a t : ℝ) := -t*a-Real.log (base (Real.exp (-t)))

def shortfall (q : Selection) (a : ℝ) (m : ℕ) (x : History) (T : ℕ) : Prop :=
  ∃ n ≤ T, m ≤ selectedNumber q x n ∧ (selectedTotal q x n : ℝ) ≤ a*(selectedNumber q x n : ℝ)

theorem shortfall_crosses (q : Selection) {a t : ℝ} (ht : 0≤t) (hr : 0≤tiltRate a t)
    {m T : ℕ} {x : History} (hit : shortfall q a m x T) :
    crossed (Real.exp (tiltRate a t*m)) (selectedStake q t) x T := by
  obtain ⟨n,hn,large,low⟩ := hit
  refine ⟨n,hn,?_⟩
  rw [selected_wealth,Real.exp_le_exp]
  have size : (m:ℝ) ≤ selectedNumber q x n := by exact_mod_cast large
  calc
    tiltRate a t * m ≤ tiltRate a t * (selectedNumber q x n:ℝ) := mul_le_mul_of_nonneg_left size hr
    _ ≤ _ := by dsimp [tiltRate]; nlinarith [mul_le_mul_of_nonneg_left low ht]

#print axioms selectedOnPast
#print axioms selectedStake
#print axioms selectedNumber
#print axioms selectedTotal
#print axioms selected_predictable
#print axioms selected_legal
#print axioms ticket_exp
#print axioms selected_wealth
#print axioms tiltRate
#print axioms shortfall
#print axioms shortfall_crosses
end
end Erdos478.StoppedGaps
