import Green53SmallAffineAvoidance
import FormalConjecturesForMathlib.Combinatorics.Additive.Coset

/-! # Blocking and the canonical maximum coset dimension -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem missing_dimension {n d : ℕ} {B : Finset (Cube n)} (missing : ¬blocks d B) :
    n-d ≤ maxCosetDim F (Cube n) (B:Set (Cube n))ᶜ := by
  obtain ⟨S,_,rank,away⟩ := flat_from_missing missing
  apply (show n-d≤Module.finrank F S.direction by omega).trans
  apply le_csSup
  · exact ⟨n,by rintro _ ⟨V,_,rfl⟩; simpa using Submodule.finrank_le V.direction⟩
  · exact ⟨S,away,rfl⟩

theorem blocking_dimension {n d : ℕ} (len : d≤n) {B : Finset (Cube n)} (hits : blocks d B) :
    maxCosetDim F (Cube n) (B:Set (Cube n))ᶜ ≤ n-(d+1) := by
  unfold maxCosetDim
  apply csSup_le
  · exact ⟨0,⊥,by simp,by simp⟩
  rintro _ ⟨S,away,rfl⟩
  by_cases empty : S=⊥
  · rw [empty,AffineSubspace.direction_bot]; simp
  have nonempty := (AffineSubspace.nonempty_iff_ne_bot S).mpr empty
  change Module.finrank F S.direction≤n-(d+1)
  by_contra! h
  change n-(d+1)<Module.finrank F S.direction at h
  obtain ⟨x,hx,mem⟩ := meets_flat len hits S nonempty (show n≤Module.finrank F S.direction+d by omega)
  exact (away hx) mem

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.missing_dimension
#print axioms Green53MedianAffineBlocking.blocking_dimension
