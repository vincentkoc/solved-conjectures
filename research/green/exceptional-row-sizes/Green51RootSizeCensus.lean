import Green51SharpSecondaryScale
import Green51MaximumRootOrbit

/-! # Exceptional cardinality is equivalent to one translation orbit of roots -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51HyperplaneRoots
open scoped Classical Pointwise

theorem exceptional_iff_single_orbit (k : ℕ) : Exceptional k ↔
    ∀ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), B.card=k → u≠0 → B+B=univ.erase u →
      ∀ A : Finset (ZMod 2×Cube n), A+A=modified B → ∃ g : ZMod 2×Cube n, A={g}+slab {0} B := by
  constructor
  · intro exc n B u size nz hole A root
    have ub := (maximum_iff_singleton nz hole root).1
    have lb : ¬ A.card<k+1 := fun lt => exc ⟨n,B,u,A,size,nz,hole,root,lt⟩
    apply (largest_iff_translate nz hole A).mp
    simp only [largest_roots,mem_filter,mem_univ,true_and]
    exact ⟨root,by omega⟩
  · rintro unique ⟨n,B,u,A,size,nz,hole,root,less⟩
    have mem := (largest_iff_translate nz hole A).mpr (unique n B u size nz hole A root)
    simp only [largest_roots,mem_filter,mem_univ,true_and] at mem
    omega

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.exceptional_iff_single_orbit
