import Green51SmallRootCounting
import Green51RootCountSeparation

/-! # A finite error bound for primitive one-hole sumset roots at sparse sizes -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def primitiveRows (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (k : ℕ) := uniqueRows V k \ irregularRows V k

theorem primitive_iff_translates {k : ℕ} (pos : 0<k) (large : 1<Fintype.card V) (B : Finset V) :
    B∈primitiveRows V k ↔ B∈uniqueRows V k ∧
      ∀ A : Finset (ZMod 2 × V), A+A=modified B → ∃ g : ZMod 2 × V, A={g}+slab {0} B := by
  rw [primitiveRows,mem_sdiff]
  constructor
  · rintro ⟨one,other⟩
    obtain ⟨_,u,hu,only⟩ := unique_rows_data pos large B one
    refine ⟨one,fun A root => (largest_iff_translate hu only A).mp ?_⟩
    by_contra nonmax
    exact other (mem_filter.mpr ⟨one,A,root,nonmax⟩)
  · rintro ⟨one,all⟩
    refine ⟨one,?_⟩
    intro irr
    obtain ⟨_,A,h,nonmax⟩ := mem_filter.mp irr
    obtain ⟨_,u,hu,only⟩ := unique_rows_data pos large B one
    exact nonmax ((largest_iff_translate hu only A).mpr (all A h))

theorem regular_partition (k : ℕ) : (primitiveRows V k).card+(irregularRows V k).card=(uniqueRows V k).card :=
  card_sdiff_add_card_eq_card (filter_subset _ _)

theorem sparse_error (k : ℕ) (large : 16≤Fintype.card V) (size : 336≤k)
    (half : 2*k≤Fintype.card V) (cubic : 8*k^3≤(Fintype.card V)^2) :
    Fintype.card V*(irregularRows V k).card ≤ (Fintype.card V).choose k :=
  (Nat.mul_le_mul_left _ (irregular_bound k (by omega) (by omega))).trans (finite_separation _ _ large size half cubic)

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.primitiveRows
#print axioms Green51OneHoleRoots.primitive_iff_translates
#print axioms Green51OneHoleRoots.regular_partition
#print axioms Green51OneHoleRoots.sparse_error
