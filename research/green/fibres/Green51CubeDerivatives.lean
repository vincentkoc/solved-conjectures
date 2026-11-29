import Mathlib.FieldTheory.Finite.GaloisField
import Green51SurjectiveDerivatives

/-! # Transport of derivative coverage to binary cubes -/

namespace Green51FibreGraphs
open Finset
open scoped Pointwise Classical
abbrev F := ZMod 2
abbrev Cube (n : ℕ) := Fin n → F

theorem complete_transport {X Y G H : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G] [AddCommGroup H]
    [Module F X] [Module F Y] [Module F G] [Module F H] {f : X → G} (h : Complete f)
    (a : Y ≃ₗ[F] X) (b : G ≃ₗ[F] H) : Complete (fun x => b (f (a x))) := by
  refine ⟨fun v => ?_, fun y ny v => ?_⟩
  · obtain ⟨u, hu⟩ := h.1 (b.symm v)
    exact ⟨a.symm u, by simp [hu]⟩
  · obtain ⟨u, hu⟩ := h.2 (a y) (by simpa using ny) (b.symm v)
    exact ⟨a.symm u, by simpa only [map_add, LinearEquiv.apply_symm_apply] using congrArg b hu⟩

theorem cube_complete (m n : ℕ) (hm : 0 < m) (hn : 2*m ≤ n) : ∃ f : Cube n → Cube m, Complete f := by
  classical
  let K := GaloisField 2 m
  have dim : Module.finrank F K = m := GaloisField.finrank 2 (by omega)
  let X := (K×K)×Cube (n-2*m)
  let a : Cube n ≃ₗ[F] X := LinearEquiv.ofFinrankEq _ _ (by
    simp only [X, Cube, Module.finrank_prod, Module.finrank_fin_fun, dim]
    omega)
  let b : K ≃ₗ[F] Cube m := LinearEquiv.ofFinrankEq _ _ (by simpa [Cube] using dim)
  have h := pad_complete (V := Cube (n-2*m)) (mul_complete (K := K))
  exact ⟨_, complete_transport h a b⟩

end Green51FibreGraphs

#print axioms Green51FibreGraphs.F
#print axioms Green51FibreGraphs.Cube
#print axioms Green51FibreGraphs.complete_transport
#print axioms Green51FibreGraphs.cube_complete
