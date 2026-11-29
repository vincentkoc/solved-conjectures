import Green33DisjointForcedTriangles

/-! At cofactors four and nine the two-label excess is attained.
These ordinary bases use only the prescribed seven residue classes. -/
namespace Green33CyclicTileParity
open Finset Green33ForcedCycles
open scoped Pointwise

def lift4 : Finset (ZMod ((17:ℕ+)*4)) :=
  {1,2,3,13,17,18,20,21,25,36,42,51,52,54,55,64}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lift4_covers : lift4.card=16 ∧ lift4+lift4=univ ∧
    ∀ x∈lift4,reduction 17 4 x∈sevenSeed := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro x hx
  simp only [lift4,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

def lift9 : Finset (ZMod ((17:ℕ+)*9)) :=
  {19,25,30,34,35,52,54,69,71,72,76,81,86,87,89,102,104,106,119,123,127,132,139}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lift9_covers : lift9.card=23 ∧ lift9+lift9=univ ∧
    ∀ x∈lift9,reduction 17 9 x∈sevenSeed := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro x hx
  simp only [lift9,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

#print axioms lift4_covers
#print axioms lift9_covers
end Green33CyclicTileParity
