import Green51SparseSubbasisLowerBound

/-! # The least size of a subbasis and its counting lower bound -/

open scoped Pointwise

open Finset Green50Downsets Module
open scoped Classical Pointwise
namespace Green51SparseExtraction

def feasible {n : ℕ} (A : Finset (Cube n)) (b k : ℕ) : Prop :=
  ∃ C ⊆ A,C.card=k ∧ ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
    n ≤ finrank (ZMod 2) S.direction+b ∧ ∀ z∈S,z∈C+C

noncomputable def minimum {n : ℕ} (A : Finset (Cube n)) (b : ℕ) :=
  if ex : ∃ k,feasible A b k then Nat.find ex else 2^n+1

theorem least {n : ℕ} {A : Finset (Cube n)} {b k : ℕ} (can : feasible A b k) :
    feasible A b (minimum A b) ∧ minimum A b ≤ k := by
  have ex := Exists.intro k can
  rw [minimum,dif_pos ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex can⟩

theorem binary_lower {n b k : ℕ} {A : Finset (Cube n)} (works : feasible A b k) :
    2^(n-b) ≤ k^2 := by
  obtain ⟨C,_,rfl,S,live,dim,inside⟩ := works
  have bound := necessary_size C S live dim inside
  have cpos : 0<C.card := by
    obtain ⟨x,hx⟩ := live
    obtain ⟨y,hy,_,_,_⟩ := mem_add.mp (inside x hx)
    exact card_pos.mpr ⟨y,hy⟩
  refine bound.trans ?_
  rw [Nat.choose_two_right]
  have half := Nat.div_le_self (C.card*(C.card-1)) 2
  have id : C.card-1+1=C.card := by omega
  nlinarith only [half,congrArg (C.card*·) id,cpos]

end Green51SparseExtraction

#print axioms Green51SparseExtraction.feasible
#print axioms Green51SparseExtraction.minimum
#print axioms Green51SparseExtraction.least
#print axioms Green51SparseExtraction.binary_lower
