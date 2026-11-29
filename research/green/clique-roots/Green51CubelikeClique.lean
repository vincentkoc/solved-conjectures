import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Clique
import Green51CubeRootSize

/-! # Cliques and allowable binary sums -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

theorem cayley_clique_iff (R B : Finset G) (zero : 0 ∈ R) :
    (SimpleGraph.addCayley (R : Set G)).IsClique (B : Set G) ↔ B + B ⊆ R := by
  have neg (x : G) : -x = x := neg_eq_of_add_eq_zero_left (ZModModule.add_self x)
  constructor
  · intro clique z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    by_cases eq : x = y
    · simpa only [eq, ZModModule.add_self] using zero
    · have adj := (SimpleGraph.addCayley_adj _ x y).mp (clique hx hy eq)
      simpa only [neg, add_comm y x, or_self, mem_coe] using adj.2
  · intro safe x hx y hy ne
    exact (SimpleGraph.addCayley_adj _ x y).mpr ⟨ne, Or.inl (by
      simpa only [neg, mem_coe] using safe (add_mem_add hx hy))⟩

theorem cayley_maximum {R T : Finset G} (zero : 0 ∈ R) (good : Good R T)
    (cap : ∀ B, Good R B → B.card ≤ T.card) :
    (SimpleGraph.addCayley (R : Set G)).cliqueNum = T.card := by
  let Γ := SimpleGraph.addCayley (R : Set G)
  have ht := (cayley_clique_iff R T zero).mpr good.2
  apply Nat.le_antisymm _ ht.card_le_cliqueNum
  obtain ⟨B, hB⟩ := Γ.exists_isNClique_cliqueNum
  obtain ⟨clique, eq⟩ := hB
  obtain ⟨S, ok, le, _⟩ := normalize zero ((cayley_clique_iff R B zero).mp clique)
  exact eq ▸ le.trans (cap _ ok)
end Green51FibreGraphs

#print axioms Green51FibreGraphs.cayley_clique_iff
#print axioms Green51FibreGraphs.cayley_maximum
