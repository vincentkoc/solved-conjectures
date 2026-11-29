import Green51ShortRelationCode

/-! # The Fano obstruction at four independent relations -/

namespace Green51RetractionBoundary
open Finset Green53ParityThreshold Green51GirthFrame Green51ShortRelationCode
open scoped Pointwise
abbrev V := Fin 3 → F

/-- All seven points of the binary Fano plane, and the three nonzero vectors of a coordinate plane. -/
def seven : Finset V := univ.erase 0
def three : Finset V := seven.filter (fun v => v 2 = 0)

theorem fano_counts : seven.card = 7 ∧ three.card = 3 ∧
    (relations seven).card = 16 := by decide +kernel

theorem fano_circuit : ShortestOddCircuit seven three := by
  unfold ShortestOddCircuit
  decide +kernel

/-- Even an arbitrary vertex map from the eight-clique cannot land in the four vertices
of the folded triangle while carrying all nonzero differences to nonzero differences. -/
theorem fano_no_map : ¬∃ f : V → V, ∀ x y, x+y ∈ seven → f x+f y ∈ three := by
  rintro ⟨f,h⟩
  have nz : (0:V) ∉ three := by decide
  have neigh (x y : V) (ne : x ≠ y) : x+y ∈ seven := by
    apply mem_erase.mpr
    refine ⟨?_, mem_univ _⟩
    intro z
    have e := eq_neg_of_add_eq_zero_left z
    exact ne (e.trans (neg_eq_of_add_eq_zero_left (ZModModule.add_self _)))
  have inj : Function.Injective f := by
    intro x y he
    by_contra n
    have z := h x y (neigh x y n)
    rw [he,ZModModule.add_self] at z
    exact nz z
  let g (x : V) := f 0 + f x
  have gi : Function.Injective g := fun _ _ e => inj (add_left_cancel e)
  have sub : seven.image g ⊆ three := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h 0 x (by simpa using hx)
  have card := card_le_card sub
  rw [card_image_of_injective _ gi, fano_counts.1, fano_counts.2.1] at card
  omega

end Green51RetractionBoundary

#print axioms Green51RetractionBoundary.V
#print axioms Green51RetractionBoundary.seven
#print axioms Green51RetractionBoundary.three
#print axioms Green51RetractionBoundary.fano_counts
#print axioms Green51RetractionBoundary.fano_circuit
#print axioms Green51RetractionBoundary.fano_no_map
