import Green51UnorderedOrbitRelations
import Green51MinimalHorizontalCircuits
import Green51ProjectedOmissionInclusions

/-! # Probability that a minimal projected relation survives -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51PowerOrbitOptima Green51RandomCubicWindow
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def circuitAt (H : Finset K) (r : ℕ) (S : Finset (K×K)) : Prop :=
  ∃ C∈zeroSets H r,circuit C ∧ C ⊆ S.image Prod.fst

theorem circuit_cost (H : Finset K) (w : F) (n k : ℕ) (C : Finset K) (hc : C∈zeroSets H (k+3)) :
    event_mean (fun u : Fin n → K×K =>
      circuit C ∧ C ⊆ (omitted (H ×ˢ univ) w u).image Prod.fst) ≤
      ((Fintype.card K:ℝ)*rate n)^(k+2) := by
  classical
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hc).1
  by_cases h : circuit C
  · obtain ⟨a,ha⟩ := h.1
    have er : (C.erase a).card=k+2 := by rw [card_erase_of_mem ha,sz];omega
    have bd := projected_inclusion H (C.erase a) ((erase_subset _ _).trans sub) w n (erase_independent C h ha)
    rw [er] at bd
    apply le_trans _ bd
    apply finite_mean_mono
    intro u
    split_ifs with first second second
    · rfl
    · exact (second ((erase_subset a C).trans first.2)).elim
    · norm_num
    · rfl
  · unfold event_mean
    simp only [h,false_and,if_false,finite_mean_const]
    unfold rate
    positivity

theorem circuit_at_bound {j : ℕ} (pos : 0<j) (w : F) (n k : ℕ) :
    let H := orbit K j
    event_mean (fun u : Fin n → K×K => circuitAt H (k+3) (omitted (H ×ˢ univ) w u)) ≤
      ((H.card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/H.card)*
        ((H.card:ℝ)*(Fintype.card K*rate n))^(k+2)/(k+3).factorial := by
  let H := orbit K j
  let Q := (Fintype.card K:ℝ)*rate n
  let err := (H.card:ℝ)/Fintype.card K+Real.sqrt (Fintype.card K)/H.card
  have bd := marked_union (zeroSets H (k+3)) (fun C (u : Fin n → K×K) =>
    circuit C ∧ C ⊆ (omitted (H ×ˢ univ) w u).image Prod.fst)
  refine bd.trans ((sum_le_sum (fun C hC => circuit_cost H w n k C hC)).trans ?_)
  simp only [sum_const,nsmul_eq_mul]
  change _ * Q^(k+2) ≤ err*((H.card:ℝ)*Q)^(k+2)/(k+3).factorial
  calc
    _ ≤ ((H.card:ℝ)^(k+2)*err/(k+3).factorial)*Q^(k+2) := by
      apply mul_le_mul_of_nonneg_right (zero_sets_bound pos k)
      unfold Q rate
      positivity
    _ = _ := by rw [mul_pow];ring

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.circuitAt
#print axioms Green51AdaptiveShearRepair.circuit_cost
#print axioms Green51AdaptiveShearRepair.circuit_at_bound
