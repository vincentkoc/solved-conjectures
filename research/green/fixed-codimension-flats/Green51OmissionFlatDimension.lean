import Green51QuotientFibreTrials
import Green53AffineBlockingDimension
import Green51FullOmissionDiscrepancy

/-! # The actual maximum coset dimension and its quotient witnesses -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles Green51GrowingOmissionLaw Green53MedianAffineBlocking
open scoped Classical Pointwise

theorem avoidance_iff {d r : ℕ} (D : Finset (Cube d)) : avoidsFlat r D ↔ ¬blocks r D := by
  simp only [avoidsFlat,blocks,not_forall,Classical.not_imp,not_exists,not_and,exists_prop]

theorem dimension_test {d r : ℕ} (room : r< d) (D : Finset (Cube d)) :
    avoidsFlat r D ↔ d-r≤ maxCosetDim (ZMod 2) (Cube d) (D:Set (Cube d))ᶜ := by
  rw [avoidance_iff]
  refine ⟨fun h => missing_dimension h,fun h b => ?_⟩
  have no := blocking_dimension room.le b
  omega

theorem punctured_sumset {d : ℕ} (A : Finset (Cube d)) :
    maxCosetDim (ZMod 2) (Cube d) (↑((univ.erase 0)∩(A+A)ᶜ : Finset (Cube d)) : Set (Cube d))ᶜ=
    maxCosetDim (ZMod 2) (Cube d) ((A+A:Finset _) : Set _) := by
  have shell : (↑((univ.erase 0)∩(A+A)ᶜ : Finset (Cube d)) : Set (Cube d))ᶜ=
      insert 0 ((A+A:Finset _) : Set _) := by
    ext x
    simp only [Set.mem_compl_iff,mem_coe,mem_inter,mem_erase,mem_univ,and_true,mem_compl,Set.mem_insert_iff]
    tauto
  rw [shell]
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simp [maxCosetDim_singleton,maxCosetDim_empty]
  · have zero : (0:Cube d)∈A+A := ZModModule.add_self a ▸ add_mem_add ha ha
    have eq : insert (0 : Cube d) (↑(A+A) : Set (Cube d))=(↑(A+A) : Set (Cube d)) := Set.insert_eq_of_mem zero
    rw [eq]

theorem flat_event {n r : ℕ} (room : r< n+2) (A : Finset (Cube (n+2))) :
    avoidsFlat r (sites n∩omitted A) ↔
    n+2-r≤ maxCosetDim (ZMod 2) (Cube (n+2)) ((A+A:Finset _) : Set _) := by
  rw [dimension_test room]
  exact iff_of_eq (congrArg (fun v : ℕ => n+2-r≤v) (punctured_sumset A))

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.avoidance_iff
#print axioms Green51FixedCodimensionFlats.dimension_test
#print axioms Green51FixedCodimensionFlats.punctured_sumset
#print axioms Green51FixedCodimensionFlats.flat_event
