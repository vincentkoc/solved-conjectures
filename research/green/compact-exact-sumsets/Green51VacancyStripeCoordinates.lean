import Green51ComplementaryAxisCuts

/-! # A missed sum needs two bad coordinates -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators
namespace Green51ExactMasks
variable {V K : Type*} [AddCommGroup V] [AddCommGroup K] [Fintype V] [Fintype K]
  [DecidableEq V] [DecidableEq K]

def offsets (f : Fin 3 → V →+ K) (D : Finset V) (i : Fin 3) : Finset K :=
  (univ.erase i).biUnion fun j => (cut f D j).image (f i)

theorem offset_bound {f : Fin 3 → V →+ K} (coords : Coordinates f) (D : Finset V) (i : Fin 3) :
    (offsets f D i).card ≤ 4 * D.card := by
  calc (offsets f D i).card ≤ ∑ j ∈ univ.erase i,((cut f D j).image (f i)).card := card_biUnion_le
       _ ≤ ∑ _j ∈ univ.erase i,2 * D.card := sum_le_sum fun j _ => card_image_le.trans (cut_bound coords D j)
       _ = 4 * D.card := by simp [card_erase_of_mem];ring

theorem missed_pair {f : Fin 3 → V →+ K} (coords : Coordinates f) (D : Finset V)
    {x : V} (hole : x ∉ pruned f D + pruned f D) {i j : Fin 3} (ij : i ≠ j) :
    f i x ∈ offsets f D i ∨ f j x ∈ offsets f D j := by
  obtain ⟨a,eq⟩ := (coords i j ij).surjective (0,f j x)
  have az : f i a = 0 := congrArg Prod.fst eq
  have av : f j a = f j x := congrArg Prod.snd eq
  let b := x-a
  have bz : f j b = 0 := by simp [b,av]
  have bv : f i b = f i x := by simp [b,az]
  by_cases ac : a ∈ cut f D i
  · exact Or.inr (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨ij,mem_univ _⟩,mem_image.mpr ⟨a,ac,av⟩⟩)
  by_cases bc : b ∈ cut f D j
  · exact Or.inl (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ij.symm,mem_univ _⟩,mem_image.mpr ⟨b,bc,bv⟩⟩)
  have p (a : V) (i : Fin 3) (zero : f i a = 0) (clear : a ∉ cut f D i) : a ∈ pruned f D :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,zero⟩,clear⟩⟩
  exact False.elim (hole (mem_add.mpr ⟨a,p a i az ac,b,p b j bz bc,by dsimp [b];abel⟩))

def stripPair (f : Fin 3 → V →+ K) (D : Finset V) (i j : Fin 3) : Finset V :=
  univ.filter fun x => f i x ∈ offsets f D i ∧ f j x ∈ offsets f D j

theorem double_bad {f : Fin 3 → V →+ K} (coords : Coordinates f) (D : Finset V) {i j : Fin 3} (ij : i ≠ j) :
    (stripPair f D i j).card ≤ (4 * D.card)^2 := by
  have count : (stripPair f D i j).card ≤ (offsets f D i ×ˢ offsets f D j).card :=
    card_le_card_of_injOn (fun x => (f i x,f j x)) (fun _ h => mem_product.mpr (mem_filter.mp h).2)
      (coords i j ij).injective.injOn
  rw [card_product] at count
  simpa only [pow_two] using count.trans (Nat.mul_le_mul (offset_bound coords D i) (offset_bound coords D j))

end Green51ExactMasks

#print axioms Green51ExactMasks.offset_bound
#print axioms Green51ExactMasks.missed_pair
#print axioms Green51ExactMasks.double_bad
