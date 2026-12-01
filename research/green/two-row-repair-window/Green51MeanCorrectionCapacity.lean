import Green51UniformPairedFibreMass
import Green51FiniteIncidenceMoments

/-! # Mean size of the ambient correction space for a uniform trace history -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51BalancedOmissions
open Green51LabelledCoverPaths
open scoped Classical BigOperators

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem paired_mean (w : F) (n : ℕ) :
    finite_mean (fun u : Fin n → K×K => ((pairedFibres (historyMap u) (fun _ => w)).card:ℝ)) ≤
      1+2*(Fintype.card K:ℝ)^2*rate n := by
  classical
  let hit := fun (p : K×K) (u : Fin n → K×K) => p∈pairedFibres (historyMap u) (fun _ => w)
  have count (u : Fin n → K×K) :
      ((pairedFibres (historyMap u) (fun _ => w)).card:ℝ)=∑ p,if hit p u then (1:ℝ) else 0 := by
    simp only [hit,sum_boole,filter_mem_eq_inter,univ_inter]
  simp_rw [count]
  rw [finite_mean_sum]
  have each (p : K×K) : event_mean (hit p) ≤ (if p=0 then (1:ℝ) else 0)+2*rate n := by
    by_cases zero : p=0
    · rw [if_pos zero]
      have le := (event_unit (hit p)).2
      have pos : 0≤rate n := by unfold rate; positivity
      linarith
    · rw [if_neg zero,zero_add]
      exact paired_nonzero_bound p zero w n
  have ih (p : K×K) : finite_mean (fun u => if hit p u then (1:ℝ) else 0)=event_mean (hit p) := by
    unfold event_mean
    apply congrArg finite_mean
    funext u
    by_cases h : hit p u <;> simp [h]
  simp_rw [ih]
  calc
    _ ≤ ∑ p : K×K,((if p=0 then (1:ℝ) else 0)+2*rate n) := sum_le_sum (fun p _ => each p)
    _ = 1+2*(Fintype.card K:ℝ)^2*rate n := by simp [sum_add_distrib,Fintype.card_prod];ring

end Green51RepairCapacity

#print axioms Green51RepairCapacity.paired_mean
