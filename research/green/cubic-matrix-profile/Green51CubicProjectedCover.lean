import Green51CubicQuotientFibreTest
import Green51CriticalCubicParityWindow

/-! # coverage by cubic graphs as a test on a quotient matrix -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit
open Green51PowerOrbitOptima Green51PowerSubspaceCovers Green51CriticalCubicParity
open Green51CubicRelationRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem projected_cover {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K=2^m)
    (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ)
    (full : ∀ s : K,s ≠ 0 ↔ s∈orbit K (2^(e+m)-3)) :
    let B := rightMap u 0 0
    let C := B.range.mkQ.comp (reciprocalMap u b)
    let y := B.range.mkQ (-parityVector K I)
    Covers u b z e ↔ (y=0 → Function.Injective C) ∧ (y≠0 → y∉C.range) := by
  dsimp only
  rw [full_orbit hm card u b z nu e full,←avoids_nonzero]
  constructor
  · intro h s eq
    obtain ⟨t,ht⟩ := (fibre_to_quotient (reciprocalMap u b) (rightMap u 0 0) (-parityVector K I) s).mpr eq
    exact h (s,t) ht
  · intro h p hp
    rcases p with ⟨s,t⟩
    exact h s ((fibre_to_quotient (reciprocalMap u b) (rightMap u 0 0) (-parityVector K I) s).mp ⟨t,hp⟩)

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.projected_cover
