import Mathlib

/-! Normalized projective columns for the ternary Golay syndrome space.
After fixing five coordinate columns and the all-ones column, three
partitions of each of the other four coordinates remain. -/
namespace Green33GolayAffine
open Finset
abbrev V := Fin 5 → ZMod 3
abbrev Code := Fin 5 → Fin 3

def column : Fin 5 → Fin 3 → V := ![![![0,1,1,2,2],![0,1,2,1,2],![0,1,2,2,1]],![![1,0,1,2,2],![1,0,2,1,2],![1,0,2,2,1]],![![1,1,0,2,2],![1,2,0,1,2],![1,2,0,2,1]],![![1,1,2,0,2],![1,2,1,0,2],![1,2,2,0,1]],![![1,1,2,2,0],![1,2,1,2,0],![1,2,2,1,0]]]

def weight (v : V) : ℕ := (univ.filter fun i=>v i≠0).card

/-- Distinct columns must differ in at least three entries after either choice of sign. -/
def compatible (c : Code) : Prop :=
  ∀ i j : Fin 5, i≠j → 3≤weight (column i (c i)+column j (c j)) ∧
    3≤weight (column i (c i)-column j (c j))

def representative : Code := ![0,1,2,1,0]

private def systems : Fin 6 → Code := ![![0,1,2,1,0],![0,2,1,0,1],![1,0,1,2,0],![1,2,0,1,2],![2,0,2,0,2],![2,1,0,2,1]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem six_systems (c : Code) : compatible c ↔ ∃ i, c=systems i := by
  have all : ∀ c : Code, (∀ i j : Fin 5, i≠j →
      3≤weight (column i (c i)+column j (c j)) ∧
      3≤weight (column i (c i)-column j (c j))) ↔ ∃ i,c=systems i := by decide +kernel
  exact all c

def unit (i : Fin 5) : V := fun j => if i=j then 1 else 0

def vectors (c : Code) : Finset V :=
  {1,-1} ∪ univ.biUnion (fun i : Fin 5 =>
    {unit i,-unit i,column i (c i),-column i (c i)})

private def coords : Fin 6→Fin 5→Fin 5 := ![![0,1,2,3,4],![0,1,2,4,3],![0,1,3,2,4],![0,1,3,4,2],![0,1,4,2,3],![0,1,4,3,2]]
private def inverseCoords : Fin 6→Fin 5→Fin 5 := ![![0,1,2,3,4],![0,1,2,4,3],![0,1,3,2,4],![0,1,4,2,3],![0,1,3,4,2],![0,1,4,3,2]]

private def reorder (i : Fin 6) : V ≃+ V where
  toFun v j := v (coords i j)
  invFun v j := v (inverseCoords i j)
  left_inv v := by
    funext j
    exact congrArg v ((show ∀ i j,coords i (inverseCoords i j)=j by decide +kernel) i j)
  right_inv v := by
    funext j
    exact congrArg v ((show ∀ i j,inverseCoords i (coords i j)=j by decide +kernel) i j)
  map_add' _ _ := rfl

/-- After normalizing the two first coordinates it is enough to permute
the remaining three to obtain the same signed set of 22 vectors. -/
theorem single_orbit (c : Code) (h : compatible c) :
    ∃ e : V ≃+ V, (vectors c).image e=vectors representative := by
  obtain ⟨i,rfl⟩ := (six_systems c).mp h
  refine ⟨reorder i,?_⟩
  have all : ∀ i, (vectors (systems i)).image (reorder i)=vectors representative := by decide +kernel
  exact all i

#print axioms single_orbit
#print axioms six_systems
end Green33GolayAffine
