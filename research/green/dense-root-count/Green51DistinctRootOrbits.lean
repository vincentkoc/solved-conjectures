import Green51DenseAlternativeRows
import Green51MaximumRootOrbit

/-! # Membership witnessed by two actual roots in distinct translation orbits -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51BoundaryPairs Green51HyperplaneRoots Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem two_orbits_iff {k : ℕ} (hk : 0< k) (large : 1< Fintype.card V) (B : Finset V) :
    B∈irregularRows V k ↔ B.card=k ∧ (∃ u : V, u≠0 ∧ B+B=univ.erase u) ∧
      ∃ P Q : Finset (ZMod 2×V), P+P=modified B ∧ Q+Q=modified B ∧ ∀ g : ZMod 2×V, Q≠{g}+P := by
  constructor
  · intro h
    obtain ⟨one,Q,sq,small⟩ := mem_filter.mp h
    obtain ⟨sz,u,nu,hole⟩ := unique_rows_data hk large B one
    refine ⟨sz,⟨u,nu,hole⟩,slab {0} B,Q,rfl,sq,fun g eq => small ?_⟩
    exact (largest_iff_translate nu hole Q).mpr ⟨g,eq⟩
  · rintro ⟨sz,⟨u,nu,hole⟩,P,Q,sp,sq,ne⟩
    refine mem_filter.mpr ⟨sz ▸ one_hole_mem nu hole,?_⟩
    by_cases small : P∈largest_roots B
    · refine ⟨Q,sq,?_⟩
      intro big
      obtain ⟨x,hx⟩ := (largest_iff_translate nu hole P).mp small
      obtain ⟨y,hy⟩ := (largest_iff_translate nu hole Q).mp big
      apply ne (y+x)
      rw [hy,hx,←add_assoc,singleton_add_singleton,add_assoc,ZModModule.add_self,add_zero]
    · exact ⟨P,sp,small⟩

theorem modified_count (k : ℕ) :
    ((irregularRows V k).image modified).card=(irregularRows V k).card :=
  card_image_of_injective _ modified_injective

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.two_orbits_iff
#print axioms Green51ExceptionalRoots.modified_count
