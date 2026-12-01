import Erdos722SublineOptionHistogram

/-! Remove all coordinates already prescribed by the chart or by the
extra assignments when enumerating possible fourth and later points. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

noncomputable def usedCoordinates (A : Set K) : Finset K :=
  univ.filter fun x ↦ x∈A ∨ x=0 ∨ x=1

noncomputable def unusedOfDegree (A : Set K) (e : ℕ) : Finset K :=
  univ.filter fun x : K ↦ x∉usedCoordinates A ∧ nextDegree A x=e

theorem next_degree_one (A : Set K) (x : K) :
    nextDegree A x=1 ↔ x∈Subfield.closure A := by
  simpa only [Nat.dvd_one] using degree_divides_iff_mem A (Subfield.closure A) le_rfl
    (h:=1) (pow_one _).symm x

theorem used_degree_one (A : Set K) {x : K} (hx : x∈usedCoordinates A) : nextDegree A x=1 := by
  apply (next_degree_one A x).mpr
  rcases (mem_filter.mp hx).2 with h|rfl|rfl
  · exact Subfield.subset_closure h
  · exact (Subfield.closure A).zero_mem
  · exact (Subfield.closure A).one_mem

theorem unassigned_rigid_count (A : Set K) :
    (unusedOfDegree A 1).card=
      Nat.card (Subfield.closure A)-(usedCoordinates A).card := by
  let fixed := univ.filter fun x : K ↦ nextDegree A x=1
  have size : fixed.card=Nat.card (Subfield.closure A) := by
    simpa only [Nat.dvd_one,pow_one] using next_degree_cumulative A (h:=1) (one_dvd _)
  have heq : (univ.filter fun x : K ↦ x∉usedCoordinates A ∧ nextDegree A x=1)=fixed \ usedCoordinates A := by
    ext x
    simp only [fixed,mem_filter,mem_univ,true_and,mem_sdiff,and_comm]
  rw [unusedOfDegree,heq,card_sdiff_of_subset (fun x hx ↦ mem_filter.mpr ⟨mem_univ x,used_degree_one A hx⟩),size]

theorem unassigned_nontrivial (A : Set K) {e : ℕ} (he : e≠1) :
    unusedOfDegree A e=
      univ.filter (fun x : K ↦ nextDegree A x=e) := by
  ext x
  simp only [unusedOfDegree,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun eq ↦ ⟨fun hx ↦ he (eq.symm.trans (used_degree_one A hx)),eq⟩⟩

#print axioms usedCoordinates
#print axioms unusedOfDegree
#print axioms next_degree_one
#print axioms used_degree_one
#print axioms unassigned_rigid_count
#print axioms unassigned_nontrivial
end Erdos722.SublineInterpolation
