import Green51GreedyAllowedPairs
import Green51ThreeAxisCover

/-! # Small witnesses preserving a prescribed complement -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators
namespace Green51ExactMasks
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K] [Fintype V] [Fintype K]
  [DecidableEq V] [DecidableEq K]

theorem exact_seed (two : ∀ x : V,x+x = 0) {f : Fin 3 → V →+ K} (coords : Coordinates f)
    (D : Finset V) (miss : ∀ i d,d ∈ D → f i d ≠ 0)
    (room : 2 * D.card * (3 * Fintype.card K + 96 * D.card^2) < Fintype.card V) :
    ∃ W : Finset V, W+W = Dᶜ ∧ W.card ≤ 3 * Fintype.card K + 96 * D.card^2 := by
  classical
  obtain ⟨pc,safe,holes⟩ := partial_seed coords D miss
  let P := pruned f D
  let R := (P+P)ᶜ \ D
  have rc : R.card ≤ 48 * D.card^2 := (card_le_card sdiff_subset).trans holes
  have cap : P.card + 2 * R.card ≤ 3 * Fintype.card K + 96 * D.card^2 := by
    change P.card ≤ _ at pc
    omega
  have zero : 0 ∉ D := fun h => miss 0 0 h (map_zero _)
  obtain ⟨W,pW,cost,clean,extra⟩ := fill_pairs two D P R zero safe (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    ((Nat.mul_le_mul_left _ cap).trans_lt room)
  refine ⟨W,?_,cost.trans cap⟩
  ext x
  constructor
  · intro h
    exact mem_compl.mpr (disjoint_left.mp clean h)
  · intro hx
    by_cases already : x ∈ P+P
    · exact add_subset_add pW pW already
    · exact extra (mem_sdiff.mpr ⟨mem_compl.mpr already,mem_compl.mp hx⟩)

end Green51ExactMasks

#print axioms Green51ExactMasks.exact_seed
