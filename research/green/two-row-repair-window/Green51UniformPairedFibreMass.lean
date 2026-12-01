import Green51CubicCorrectionCapacity
import Green51TraceLabelInclusions

/-! # One-point probabilities in the two observed trace fibres -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51BalancedOmissions
open Green51LabelledCoverPaths
open scoped Classical BigOperators

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem fixed_nonzero_word (p : K×K) (nz : p≠0) (w : F) (n : ℕ) :
    event_mean (fun u : Fin n → K×K => historyMap u p=fun _ => w)=rate n := by
  classical
  let x : Fin 1 → K×K := fun _ => p
  have ind : LinearIndependent F x := linearIndependent_unique_iff.mpr nz
  have rank : tupleRank x=1 := by simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card ind
  have pr := (tuple_inclusion univ w n 1 x (fun _ => mem_univ _)).trans (passing_mass_full _ _ _ rank)
  have single : tupleSet x={p} := by
    ext a
    simp [tuple_mem,x,eq_comm]
  rw [single,inclusion,pow_one] at pr
  change event_mean _=1/(2:ℝ)^n
  convert pr using 1
  apply congrArg event_mean
  funext u
  apply propext
  simp only [singleton_subset_iff,omitted_mem,mem_univ,true_and,funext_iff,history_apply]

theorem paired_nonzero_bound (p : K×K) (nz : p≠0) (w : F) (n : ℕ) :
    event_mean (fun u : Fin n → K×K => p∈pairedFibres (historyMap u) (fun _ => w))≤2*rate n := by
  classical
  let P := fun (a : F) (u : Fin n → K×K) => historyMap u p=fun _ => a
  have top := marked_union ({0,w} : Finset F) P
  calc
    _ ≤ event_mean (fun u => ∃ a∈({0,w} : Finset F),P a u) := by
      apply finite_mean_mono
      intro u
      split_ifs with inside hit hit
      · rfl
      · simp only [pairedFibres,mem_filter,mem_univ,true_and] at inside
        obtain eq|eq := inside
        · exact (hit ⟨0,by simp,eq⟩).elim
        · exact (hit ⟨w,by simp,eq⟩).elim
      · norm_num
      · rfl
    _ ≤ _ := top
    _ ≤ 2*rate n := by
      simp only [P,fixed_nonzero_word p nz,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (show 0≤rate n by unfold rate; positivity)
      exact_mod_cast (show ({0,w}:Finset F).card≤2 by exact (card_insert_le _ _).trans (by simp))

end Green51RepairCapacity

#print axioms Green51RepairCapacity.fixed_nonzero_word
#print axioms Green51RepairCapacity.paired_nonzero_bound
