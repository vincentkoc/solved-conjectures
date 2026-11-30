import Green36DiagonalSignChange
import Green36MixedEquationTransfer
import FormalConjectures.GreensOpenProblems.«36»

/-! # Negating the second family interchanges the two pinned double product predicates -/

open Finset Green36 Green36DiagonalSignChange Green36MixedEquationTransfer
open scoped Classical Pointwise

namespace Green36DoubleProductInvolution

variable {ι H : Type*} [AddCommGroup H]

theorem transfer (A B : ι → Finset H) :
    Green36Property A B ↔ SimultaneousDoubleProduct A (fun i => -B i) := by
  constructor
  · rintro ⟨uniq,apart⟩
    refine ⟨fun i => (diagonal_iff _ _).mp (uniq i),?_⟩
    intro i j k ne
    have h := (apart j i k ne).symm
    exact (disjoint_iff (A i) (B k) (A j) (B j)).mp h
  · rintro ⟨uniq,apart⟩
    refine ⟨fun i => (diagonal_iff _ _).mpr (uniq i),?_⟩
    intro i j k ne
    exact ((disjoint_iff (A j) (B k) (A i) (B i)).mpr (apart j i k ne)).symm

theorem reverse_transfer (A B : ι → Finset H) :
    SimultaneousDoubleProduct A B ↔ Green36Property A (fun i => -B i) := by
  simpa using (transfer A (fun i => -B i)).symm

#print axioms transfer
#print axioms reverse_transfer

end Green36DoubleProductInvolution
