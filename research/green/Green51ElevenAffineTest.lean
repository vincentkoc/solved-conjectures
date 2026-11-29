import Green51SeventeenSpectrum
import Green51AffineRankTest

/-! # Testing affine three-space avoidance in eleven dimensions -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PerfectColumns Green51PairedTypes
open Green51ShortenedColumns Green51ShortenedCompletions Green51ShortenedProfiles Green51ExtensionFibres
open Green51SeventeenSpectrum
namespace Green51ElevenDeletions
local notation "F" => ZMod 2
local notation "V" => Cube 11

theorem affine_test (A : Finset V) (large : 5≤A.card) :
    (¬ ∃ p,FlatAt A p) ↔ ¬FlatAt A 0 ∧ sixteens A=∅ := by
  constructor
  · intro h
    refine ⟨fun z => h ⟨0,z⟩,eq_empty_iff_forall_notMem.mpr (fun T hit => ?_)⟩
    obtain ⟨mem,z⟩ := mem_filter.mp hit
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
    exact h ((Green51AffineRankTest.affine_iff A large).mpr (Or.inr ⟨T,sub,sz,z,by
      simpa [Cube] using Submodule.finrank_le (directions T)⟩))
  · rintro ⟨noLin,noSix⟩ h
    rcases (Green51AffineRankTest.affine_iff A large).mp h with h|h
    · exact noLin ((flat_zero A).mpr ((Green51SparseDimensions.linear_three_iff A large).mpr h))
    · obtain ⟨T,sub,sz,z,_⟩ := h
      have mem : T∈sixteens A := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,z⟩
      rw [noSix] at mem
      exact notMem_empty _ mem

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.affine_test
