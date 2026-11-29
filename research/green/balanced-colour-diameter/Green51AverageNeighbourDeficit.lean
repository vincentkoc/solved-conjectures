import Green51ForbiddenNeighbourCounts

/-! # Charging omitted and duplicate neighbours across an entire slice -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem deleted_neighbours (A T : Finset V) (j : ℕ) (z : V) :
    ∑ C∈avoiding A T j,(translate z C\A).card ≤
      (Fintype.card V-A.card)*(avoiding A T (j-1)).card := by
  let S := avoiding A T j
  let U := univ\A
  let rel := fun (C : Finset V) (x : V) => x+z∈C
  have sizes (C : Finset V) : translate z C\A=U.bipartiteAbove rel C := by
    ext x
    simp [U,rel,bipartiteAbove,mem_translate,and_comm]
  calc _ = ∑ C∈S,(U.bipartiteAbove rel C).card := sum_congr rfl (fun C _ => congrArg card (sizes C))
       _ = ∑ x∈U,(S.bipartiteBelow rel x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
       _ ≤ ∑ _x∈U,(avoiding A T (j-1)).card := sum_le_sum (fun x _ => avoid_containing_one A T j (x+z))
       _ = _ := by simp [U,card_sdiff_of_subset (subset_univ A)]

theorem duplicate_neighbours (A T : Finset V) (j : ℕ) {z w : V} (ne : z≠w) :
    ∑ C∈avoiding A T j,(translate z C∩translate w C).card ≤
      Fintype.card V*(avoiding A T (j-2)).card := by
  let S := avoiding A T j
  let U : Finset V := univ
  let rel := fun (C : Finset V) (x : V) => x+z∈C ∧ x+w∈C
  have sizes (C : Finset V) : translate z C∩translate w C=U.bipartiteAbove rel C := by
    ext x
    simp [U,rel,bipartiteAbove,mem_translate]
  calc _ = ∑ C∈S,(U.bipartiteAbove rel C).card := sum_congr rfl (fun C _ => congrArg card (sizes C))
       _ = ∑ x∈U,(S.bipartiteBelow rel x).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
       _ ≤ ∑ _x∈U,(avoiding A T (j-2)).card := sum_le_sum (fun x _ =>
         avoid_containing_two A T j (fun e : x+z=x+w => ne (add_left_cancel e)))
       _ = _ := by simp [U]

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.deleted_neighbours
#print axioms Green51BalancedOmissions.duplicate_neighbours
