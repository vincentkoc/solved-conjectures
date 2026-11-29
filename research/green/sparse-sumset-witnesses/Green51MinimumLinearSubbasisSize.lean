import Green51MinimumSubbasisSize

/-! # The minimum cardinality for a linear subspace witness -/

open scoped Pointwise

open Finset Green50Downsets Module
open scoped Classical Pointwise
namespace Green51SparseExtraction

def linearFeasible {n : ℕ} (A : Finset (Cube n)) (b k : ℕ) : Prop :=
  ∃ C ⊆ A,C.card=k ∧ ∃ H : Submodule (ZMod 2) (Cube n),
    n ≤ finrank (ZMod 2) H+b ∧ ∀ z∈H,z∈C+C

noncomputable def linearMinimum {n : ℕ} (A : Finset (Cube n)) (b : ℕ) :=
  if ex : ∃ k,linearFeasible A b k then Nat.find ex else 2^n+1

theorem least_linear {n b k : ℕ} {A : Finset (Cube n)} (works : linearFeasible A b k) :
    linearFeasible A b (linearMinimum A b) ∧ linearMinimum A b ≤ k := by
  have ex := Exists.intro k works
  rw [linearMinimum,dif_pos ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex works⟩

theorem affine_of_linear {n b k : ℕ} {A : Finset (Cube n)} (works : linearFeasible A b k) :
    feasible A b k := by
  obtain ⟨C,sub,sz,H,dim,cover⟩ := works
  exact ⟨C,sub,sz,H.toAffineSubspace,⟨0,H.zero_mem⟩,by rw [Submodule.toAffineSubspace_direction];exact dim,cover⟩

end Green51SparseExtraction

#print axioms Green51SparseExtraction.linearFeasible
#print axioms Green51SparseExtraction.linearMinimum
#print axioms Green51SparseExtraction.least_linear
#print axioms Green51SparseExtraction.affine_of_linear
