import Green51FibrePartnerRoots

/-! # The exact set of smaller fibre cardinalities of nonmaximum binary roots -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green50Downsets Green51FibreGraphs Green51BoundaryPairs Green51OneHoleRoots
open scoped Classical Pointwise

theorem occurs_allowed {n c d : ℕ} (h : Occurs (Cube n) c d) : Allowed c ∧ Allowed d := by
  obtain ⟨B,u,A,nz,hole,root,hc,hd,small⟩ := h
  exact hc ▸ hd ▸ root_factors nz hole root small

theorem spectrum (c : ℕ) :
    (∃ n d, c≤d ∧ Occurs (Cube n) c d) ↔ c=4 ∨ c=8 ∨ 10≤c := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact (occurs_allowed h).1
  · intro poss
    obtain ⟨n,h⟩ := far_partners (c:=c) (d:=max c (160*c^2)) poss (le_max_right ..)
    exact ⟨n,_,le_max_left ..,h⟩

theorem exact_pair_criterion {c d : ℕ} (far : 160*c^2≤d) :
    (∃ n, Occurs (Cube n) c d) ↔ Allowed c := by
  constructor
  · rintro ⟨_,h⟩
    exact (occurs_allowed h).1
  · exact fun h => far_partners h far

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.occurs_allowed
#print axioms Green51PossibleRootFibres.spectrum
#print axioms Green51PossibleRootFibres.exact_pair_criterion
