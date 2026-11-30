import Green51TwoBitExpansion

/-! # The additive constant in the pair-covering inequality is attained -/

open scoped Pointwise

open Finset Green51CircuitMatching
namespace Green51BoundaryRank

def triangleRows (i : Fin 3) : Finset (Fin 3) := univ.erase i
def triangleLabels (_ : Fin 3) : Finset (Fin 1) := {0}

theorem triangle_equality :
    (∀ P : Finset (Fin 3),P.card=2 → ∃ i,P⊆triangleRows i) ∧
    (∀ P : Finset (Fin 3),(bits triangleRows P).card≤ P.card+(bits triangleLabels P).card) ∧
    2*(univ : Finset (Fin 3)).card=3*(univ : Finset (Fin 1)).card+3 := by decide

end Green51BoundaryRank

#print axioms Green51BoundaryRank.triangle_equality
