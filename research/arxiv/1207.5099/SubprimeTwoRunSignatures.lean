import SubprimeTwoRunTree

/-! Residual signatures after excluding same-sign rectangles. A zero tag denotes a tail interval. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

structure Tags where
  t : ℕ
  s : ℕ
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ
deriving DecidableEq, BEq, Repr

def finiteSignatures : List Tags := [
  ⟨1,1,1,1,3,7⟩,
  ⟨1,1,1,1,7,3⟩,
  ⟨1,1,1,3,1,11⟩,
  ⟨1,1,1,5,1,5⟩,
  ⟨1,1,1,5,37,1⟩,
  ⟨1,1,1,11,1,3⟩,
  ⟨1,1,1,37,5,1⟩,
  ⟨1,1,3,1,11,1⟩,
  ⟨1,1,3,7,1,1⟩,
  ⟨1,1,5,1,1,37⟩,
  ⟨1,1,5,1,5,1⟩,
  ⟨1,1,7,3,1,1⟩,
  ⟨1,1,11,1,3,1⟩,
  ⟨1,1,37,1,1,5⟩,
  ⟨1,2,1,3,61,1⟩,
  ⟨1,2,1,5,11,1⟩,
  ⟨1,2,1,11,5,1⟩,
  ⟨1,2,1,61,3,1⟩,
  ⟨1,2,5,1,1,7⟩,
  ⟨1,2,7,1,1,5⟩,
  ⟨1,3,5,1,1,11⟩,
  ⟨1,3,11,1,1,5⟩,
  ⟨1,4,1,3,1,17⟩,
  ⟨1,4,1,13,1,3⟩,
  ⟨1,4,3,1,1,37⟩,
  ⟨1,4,3,1,13,1⟩,
  ⟨1,4,17,1,3,1⟩,
  ⟨1,4,37,1,1,3⟩,
  ⟨2,1,1,5,7,1⟩,
  ⟨2,1,1,7,5,1⟩,
  ⟨2,1,3,1,1,61⟩,
  ⟨2,1,5,1,1,11⟩,
  ⟨2,1,11,1,1,5⟩,
  ⟨2,1,61,1,1,3⟩,
  ⟨2,2,1,7,1,7⟩,
  ⟨2,2,7,1,7,1⟩,
  ⟨2,3,3,1,1,23⟩,
  ⟨2,3,23,1,1,3⟩,
  ⟨3,1,1,5,11,1⟩,
  ⟨3,1,1,11,5,1⟩,
  ⟨3,2,1,3,23,1⟩,
  ⟨3,2,1,23,3,1⟩,
  ⟨4,1,1,3,1,13⟩,
  ⟨4,1,1,3,37,1⟩,
  ⟨4,1,1,17,1,3⟩,
  ⟨4,1,1,37,3,1⟩,
  ⟨4,1,3,1,17,1⟩,
  ⟨4,1,13,1,3,1⟩]

def cross (s p q u v : ℕ) : Bool :=
  s == 1 && q == 1 && u == 1 && ((v == 3 && p != 1) || (p == 3 && v != 1))

def allowedTags (a : Tags) : Bool :=
  finiteSignatures.contains a || cross a.s a.p a.q a.u a.v || cross a.t a.u a.v a.p a.q

def indexTags (j : Axis → ℕ) : Tags :=
  let f := fun i => (atomAt i (j i)).tag
  ⟨f .t,f .s,f .p,f .q,f .u,f .v⟩

def rootBox (i : Axis) : Span := ⟨0,(grid i).size-1⟩

theorem root_valid : ValidBox rootBox := by
  intro i; cases i <;> decide

theorem root_contains (j : Axis → ℕ) (h : ∀ i, j i < (grid i).size) : Within j rootBox := by
  intro i
  exact ⟨Nat.zero_le _,Nat.le_pred_of_lt (h i)⟩

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.root_contains
