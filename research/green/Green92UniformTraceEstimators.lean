import FormalConjectures.GreensOpenProblems.«92»

/-! At deletion probability one half, weighting Boolean masks agrees exactly with Green's uniform subset count. -/
noncomputable section
namespace Green92UniformTraceEstimators
open Finset

def maskEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i∈S)
  invFun f := univ.filter fun i => f i = true
  left_inv S := by ext; simp
  right_inv f := by funext i; simp

def observed {n : ℕ} (x : Fin n → Bool) (a : Fin n → Bool) : List Bool :=
  ((List.finRange n).filter fun i => a i).map x

def report {n m : ℕ} (R : (Fin m → List Bool) → Fin n → Bool)
    (z : Fin m → List Bool) (x : Fin n → Bool) : ℝ := if R z=x then 1 else 0

theorem report_law {n m : ℕ} (R : (Fin m → List Bool) → Fin n → Bool) :
    (∀ z x, 0 ≤ report R z x) ∧ (∀ z, ∑ x, report R z x=1) := by
  classical
  constructor
  · intro z x; unfold report;split <;> norm_num
  · intro z;simp [report]

theorem observed_subset {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    observed x (maskEquiv n S)=Green92.trace x S := rfl

theorem uniform_average {n m : ℕ} (A : (Fin m → List Bool) → ℝ) (x : Fin n → Bool) :
    (∑ a : Fin m → Fin n → Bool, (∏ j, ∏ i, if a j i then (1-(1/2):ℝ) else 1/2) *
      A (fun j => observed x (a j))) =
    (∑ S : Fin m → Finset (Fin n), A (fun j => Green92.trace x (S j))) /
      Fintype.card (Fin m → Finset (Fin n)) := by
  classical
  let e := Equiv.piCongrRight (fun _ : Fin m => maskEquiv n)
  rw [← e.sum_comp]
  have wt (a : Fin m → Finset (Fin n)) :
      (∏ j, ∏ i, if e a j i then (1-(1/2):ℝ) else 1/2)=((1/2:ℝ)^n)^m := by
    norm_num
    simp only [one_div,inv_pow]
  simp_rw [wt]
  rw [← mul_sum]
  change ((1/2:ℝ)^n)^m * (∑ S : Fin m → Finset (Fin n), A (fun j => Green92.trace x (S j))) = _
  simp [div_eq_mul_inv,mul_comm]

theorem uniform_success {n m : ℕ} (R : (Fin m → List Bool) → Fin n → Bool) (x : Fin n → Bool) :
    (∑ a : Fin m → Fin n → Bool, (∏ j, ∏ i, if a j i then (1-(1/2):ℝ) else 1/2) *
      report R (fun j => observed x (a j)) x) = Green92.successProb R x := by
  rw [uniform_average (fun z => report R z x) x]
  simp [report,Green92.successProb]

#print axioms Green92UniformTraceEstimators.uniform_average
#print axioms Green92UniformTraceEstimators.maskEquiv
#print axioms Green92UniformTraceEstimators.observed
#print axioms Green92UniformTraceEstimators.report
#print axioms Green92UniformTraceEstimators.report_law
#print axioms Green92UniformTraceEstimators.observed_subset
#print axioms Green92UniformTraceEstimators.uniform_success
end Green92UniformTraceEstimators
