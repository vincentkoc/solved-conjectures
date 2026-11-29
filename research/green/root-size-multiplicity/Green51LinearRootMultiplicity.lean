import Green51ManyRootCardinalities
import Green51DyadicRootSizeWindows
import Green51OneHoleCosetDimension

/-! # Extremal root-size multiplicity and the coset dimension of the common square -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51ProfileLaws
open scoped Classical Pointwise

noncomputable def maximumSpectrum (N : ℕ) : ℕ :=
  ((univ : Finset (Finset (Cube N))).filter (fun B => B.card=2^(N-1) ∧
    ∃ u : Cube N, u≠0 ∧ B+B=univ.erase u)).sup fun B => (rootSizes B).card

theorem maximum_bounds {N : ℕ} (large : 8≤N) :
    N+3≤10*maximumSpectrum N ∧ maximumSpectrum N≤(N-1)/2+1 := by
  obtain ⟨B,u,_,nu,hole,card,l,_⟩ := all_dimensions large
  have inc : (rootSizes B).card ≤ maximumSpectrum N := le_sup (f:=fun B => (rootSizes B).card)
    (mem_filter.mpr ⟨mem_univ _,card,u,nu,hole⟩)
  constructor
  · omega
  · unfold maximumSpectrum
    apply Finset.sup_le
    intro C hc
    obtain ⟨_,sz,v,nv,sq⟩ := mem_filter.mp hc
    exact power_budget nv sq sz

theorem common_square_dimension {N : ℕ} (large : 8≤N) :
    ∃ (B : Finset (Cube N)) (u : Cube N), u≠0 ∧ B+B=univ.erase u ∧ B.card=2^(N-1) ∧
      N+3≤10*(rootSizes B).card ∧
      maxCosetDim (ZMod 2) (ZMod 2×Cube N) (modified B : Set (ZMod 2×Cube N))=N-1 := by
  obtain ⟨B,u,_,nu,hole,card,lo,_⟩ := all_dimensions large
  refine ⟨B,u,nu,hole,card,lo,?_⟩
  have h := one_hole_dimension (N-2) (V:=Cube N) (by simp [Cube]; omega) (by
    simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    have p := Nat.pow_le_pow_right (by decide : 0<2) large
    omega) B u nu hole
  simpa only [show N-2+1=N-1 by omega] using h

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.maximumSpectrum
#print axioms Green51NestedRootSizes.maximum_bounds
#print axioms Green51NestedRootSizes.common_square_dimension
