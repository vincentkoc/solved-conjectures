import BinaryMatchingMinimalSquares

/-! Replacing two parallel edges on an affine square in an elementary abelian two-group. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset

variable {V : Type*} [AddCommGroup V]

theorem add_twice (two : ∀ v : V, v+v=0) (x b : V) : x+b+b=x := by
  rw [add_assoc,two,add_zero]

def translate (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) : Pairing V where
  mate x := x+a
  back x := add_twice two x a
  free x h := ha (add_left_cancel (show x+a=x+0 by simpa using h))

open Classical in
noncomputable def square (a b x : V) : Finset V := {x,x+a,x+b,x+a+b}

theorem square_shift_a (two : ∀ v : V, v+v=0) (a b x : V) :
    square a b (x+a) = square a b x := by
  classical
  ext z
  simp only [square,mem_insert,mem_singleton,add_twice two]
  tauto

theorem square_shift_b (two : ∀ v : V, v+v=0) (a b x : V) :
    square a b (x+b) = square a b x := by
  classical
  have mid : x+b+a=x+a+b := by abel
  ext z
  simp only [square,mem_insert,mem_singleton,add_twice two,mid]
  tauto

theorem square_at (two : ∀ v : V, v+v=0) {a b x z : V} (hz : z ∈ square a b x) :
    square a b z = square a b x := by
  classical
  simp only [square,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · rfl
  · exact square_shift_a two _ _ _
  · exact square_shift_b two _ _ _
  · rw [square_shift_b two,square_shift_a two]

theorem square_mem_iff (two : ∀ v : V, v+v=0) (a b x z : V) :
    z ∈ square a b x ↔ square a b z = square a b x := by
  refine ⟨square_at two,fun h => ?_⟩
  rw [←h]
  classical simp [square]

noncomputable def switchSquare (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : V) : Pairing V := by
  classical
  let f z := if z ∈ square a b x then z+b else z+a
  have eqA (z : V) : z+a ∈ square a b x ↔ z ∈ square a b x := by
    rw [square_mem_iff two,square_mem_iff two,square_shift_a two]
  have eqB (z : V) : z+b ∈ square a b x ↔ z ∈ square a b x := by
    rw [square_mem_iff two,square_mem_iff two,square_shift_b two]
  refine ⟨f,?_,?_⟩
  · intro z
    by_cases hz : z ∈ square a b x <;> simp [f,hz,eqA,eqB,add_twice two]
  · intro z
    by_cases hz : z ∈ square a b x <;> simp [f,hz,hb,ha]

theorem switch_moved [Fintype V] (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) (x : V) :
    moved (switchSquare two ha hb x) (translate two ha) = square a b x := by
  classical
  ext z
  by_cases hz : z ∈ square a b x <;> simp [mem_moved,switchSquare,translate,hz,hba]

theorem geometric_square_card (two : ∀ v : V, v+v=0) {a b : V} (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b ≠ a) (x : V) : (square a b x).card=4 := by
  classical
  have hab : a+b ≠ 0 := by
    intro h
    have eq : a = b := by simpa [h] using (add_twice two a b).symm
    exact hba eq.symm
  have hxa : x ≠ x+a := by simpa using ha
  have hxb : x ≠ x+b := by simpa using hb
  have hxab : x ≠ x+a+b := by simpa [add_assoc] using hab
  have hxy : x+a ≠ x+b := fun h => hba (add_left_cancel h).symm
  have hxay : x+a ≠ x+a+b := by simpa using hb
  have hxby : x+b ≠ x+a+b := fun h => hxa (add_right_cancel h)
  simp [square,hxa,hxb,hxab,hxy,hxay,hxby]

#print axioms Arxiv.«2607.08630».ProfileCounts.square_at
#print axioms Arxiv.«2607.08630».ProfileCounts.switch_moved
#print axioms Arxiv.«2607.08630».ProfileCounts.geometric_square_card

end Arxiv.«2607.08630».ProfileCounts
