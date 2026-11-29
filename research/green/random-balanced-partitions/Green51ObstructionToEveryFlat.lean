import Green51AffineBlockingSamples
import Green51PairedMultiplicitySteps
import Green51SparseDeletionCost

/-! # Excluding a small family of directions prevents every common flat -/

open scoped Pointwise

open Finset Module Green50Downsets Green51PopularBlockers Green51AffineMultiplicity Green51SparseReliability
open scoped Classical Pointwise
namespace Green51PartitionFailure

theorem flat_blocker {n b : ℕ} (rank : b<n) :
    ∃ T : Finset (Cube n),0∉T ∧ T.card≤Green51PopularBlockers.cost n b ∧
      ∀ S : AffineSubspace (ZMod 2) (Cube n),n≤finrank (ZMod 2) S.direction+b → ∃ z∈T,z∈S := by
  classical
  let Z : Finset (Cube n) := univ.erase 0
  obtain ⟨T,sub,size,hit⟩ := thin b Z
  refine ⟨T,fun hz => (notMem_erase _ _) (sub hz),size,?_⟩
  intro S dim
  by_contra! no
  obtain ⟨z,hs,nz⟩ := flat_nonzero rank S dim
  exact hit S dim no z (mem_erase.mpr ⟨nz,mem_univ _⟩) hs

def joint {n L : ℕ} (C : Fin L → Finset (Cube n)) (b t : ℕ) : Prop :=
  ∃ S : AffineSubspace (ZMod 2) (Cube n),(S:Set (Cube n)).Nonempty ∧
    n≤finrank (ZMod 2) S.direction+b ∧ ∀ i,survives (C i) (S:Set (Cube n)).toFinset t

theorem flat_failure {n b t L : ℕ} {T : Finset (Cube n)}
    (hit : ∀ S : AffineSubspace (ZMod 2) (Cube n),n≤finrank (ZMod 2) S.direction+b → ∃ z∈T,z∈S)
    (C : Fin L → Finset (Cube n)) (i : Fin L) (miss : Disjoint (C i+C i) T) : ¬joint C b t := by
  rintro ⟨S,_,dim,ok⟩
  obtain ⟨z,hz,hs⟩ := hit S dim
  have inc := ok i (C i) Subset.rfl (by simp)
  exact Finset.disjoint_left.mp miss (inc (Set.mem_toFinset.mpr hs)) hz

end Green51PartitionFailure

#print axioms Green51PartitionFailure.flat_blocker
#print axioms Green51PartitionFailure.joint
#print axioms Green51PartitionFailure.flat_failure
