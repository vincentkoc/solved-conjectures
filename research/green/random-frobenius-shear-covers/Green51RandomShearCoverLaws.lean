import Green51FrobeniusRandomTransition
import Green51RandomSubfieldSeparation

/-! # original prescribed polynomial families and their uniform probability transition -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem original {m : ℕ} (dim : Module.finrank F K = m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i, u i ≠ 0) (e t : ℕ) :
    let P := ((Finset.univ.filter (fun b : I → K => Covers u b z e)).card : ℚ) / Fintype.card (I → K)
    (effectiveRank u + 3*Nat.sqrt m + t + 1 ≤ m → P*2^t ≤ 1) ∧
    (m+t ≤ effectiveRank u → (1-P)*2^t ≤ 1) :=
  dyadic_transition dim hm odd u z nu e t

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.original
