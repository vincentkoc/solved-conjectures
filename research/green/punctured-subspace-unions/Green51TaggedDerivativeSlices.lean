import Green51VerticalOmissionCovers
import Green51InverseCube

/-! # Four sumsets cover the complement of a punctured vertical subspace -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51PunctureUnions

theorem restrict_sheets {X J Y : Type*} [AddCommGroup X] [Module F X]
    [AddCommGroup J] [Module F J] [AddCommGroup Y] [Module F Y]
    (f : X×J → Y) (hc : Complete f) : hits (fun j x => f (x,j)) := by
  intro h nh v
  have nz : ((h,0) : X×J) ≠ 0 := fun e => nh (congrArg Prod.fst e)
  obtain ⟨⟨x,j⟩,val⟩ := hc.2 (h,0) nz v
  exact ⟨j,x,by simpa using val⟩

theorem four_roots (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : TwoLabels → Finset (Cube m×Cube m),covers B := by
  classical
  obtain ⟨f,hf⟩ := inverse_cube_complete m (m+2) hm le_rfl
  let e : (Cube m×TwoLabels) ≃ₗ[F] Cube (m+2) := LinearEquiv.ofFinrankEq (R := F) _ _ (by
    change Module.finrank F (Cube m×TwoLabels) = Module.finrank F (Cube (m+2))
    simp [Cube,TwoLabels,Module.finrank_prod,Module.finrank_fin_fun,F])
  have full : Complete (fun z => f (e z)) := by
    constructor
    · intro v;obtain ⟨x,hx⟩ := hf.1 v
      exact ⟨e.symm x,by simpa using hx⟩
    · intro h nh v
      have nz : e h ≠ 0 := fun eq => nh (e.map_eq_zero_iff.mp eq)
      obtain ⟨x,hx⟩ := hf.2 (e h) nz v
      exact ⟨e.symm x,by simpa using hx⟩
  exact ⟨_,graph_hits _ (restrict_sheets _ full)⟩

end Green51PunctureUnions

#print axioms Green51PunctureUnions.restrict_sheets
#print axioms Green51PunctureUnions.four_roots
