import Green53IncidenceCutoffScale
import Green53MaskedWalshRows

/-! # Finding sparse columns from the total number of nonzero matrix entries -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {I : Type*} [Fintype I]

noncomputable def incidence {n:ℕ} (b:I → V (Fin n) ≃ₗ[F] V (Fin n)) (j:Fin n) :=
  (univ.filter (fun e:I×Fin n => b e.1 (Pi.single j 1) e.2 ≠ 0)).card

theorem budget_trim (b:(n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (small:Tendsto (fun n:ℕ => ((∑ j,incidence (b n) j:ℕ):ℝ)/((n:ℝ)*Real.sqrt n)) atTop (𝓝 0)) :
    ∃ (D:ℕ → ℕ) (L:(n:ℕ) → Finset (Fin n)),
      Tendsto (fun n:ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0) ∧
      Tendsto (fun n:ℕ => (((L n)ᶜ : Finset (Fin n)).card:ℝ)/n) atTop (𝓝 0) ∧
      ∀ n,∀ j∈L n,incidence (b n) j≤D n := by
  classical
  obtain ⟨D,sd,bound⟩ := balanced_cutoff _ small
  let L (n:ℕ) := univ.filter (fun j => incidence (b n) j≤D n)
  refine ⟨D,L,sd,bound _ ?_,fun n j hj => (mem_filter.mp hj).2⟩
  intro n
  calc
    _ = ∑ _j∈(L n)ᶜ,(D n+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ j∈(L n)ᶜ,incidence (b n) j := by
      apply sum_le_sum
      intro j hj
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun le => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,le⟩)))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.incidence
#print axioms Green53ExceptionalColumns.budget_trim
