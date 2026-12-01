import Green51CubicMatrixConditioning
import Mathlib.LinearAlgebra.Span.Basic

/-! # elimination of one column in the binary missed-target law -/

open scoped Pointwise

open Finset Green51FibreBalance Green51AdaptiveFlatIdentification
open scoped Classical

namespace Green51CubicMatrixProfile

variable {W I : Type*} [AddCommGroup W] [Module F W]

theorem quotient_column (b y : W) (S : Set W) :
    let V := Submodule.span F ({b} : Set W)
    y∈Submodule.span F (insert b S) ↔ V.mkQ y∈Submodule.span F (V.mkQ '' S) := by
  let V := Submodule.span F ({b} : Set W)
  change y∈Submodule.span F (insert b S) ↔ V.mkQ y∈Submodule.span F (V.mkQ '' S)
  rw [Submodule.span_insert,←Submodule.map_span]
  change y∈V⊔Submodule.span F S ↔ y∈Submodule.comap V.mkQ (Submodule.map V.mkQ (Submodule.span F S))
  rw [Submodule.comap_map_eq,Submodule.ker_mkQ,sup_comm]

theorem column_target_ne_zero (b y : W) (ny : y ≠ 0) (diff : y ≠ b) :
    (Submodule.span F ({b} : Set W)).mkQ y ≠ 0 := by
  intro eq
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp eq)
  have cases' : a=0 ∨ a=1 := by
    change ZMod 2 at a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases cases' with rfl | rfl
  · exact ny (by simpa only [zero_smul] using ha.symm)
  · exact diff (by simpa only [one_smul] using ha.symm)

noncomputable def column_projection (I : Type*) (V : Submodule F W) :
    (I → W) →+ (I → (W ⧸ V)) where
  toFun w i := V.mkQ (w i)
  map_zero' := by funext; simp
  map_add' x y := by funext; simp

theorem column_uniform [DecidableEq I] [Fintype I] [Fintype W] (V : Submodule F W) [Fintype (W ⧸ V)]
    (T : Finset (I → (W ⧸ V))) :
    (univ.filter (fun w : I → W => (fun i => V.mkQ (w i))∈T)).card*
      Fintype.card (I → (W ⧸ V))=T.card*Fintype.card (I → W) := by
  have sur : Function.Surjective (column_projection I V) := by
    intro w
    choose f hf using fun i => V.mkQ_surjective (w i)
    exact ⟨f,funext hf⟩
  exact balanced_preimage (column_projection I V) sur T

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.quotient_column
#print axioms Green51CubicMatrixProfile.column_target_ne_zero
#print axioms Green51CubicMatrixProfile.column_projection
#print axioms Green51CubicMatrixProfile.column_uniform
