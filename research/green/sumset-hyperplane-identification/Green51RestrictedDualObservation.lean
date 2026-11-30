import Green51HiddenNormalFamily
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Every linear observation of the surviving normal space is realized by an ambient label -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Finset Green53BasisHoles Green51HiddenFlatSampling
open scoped Classical

noncomputable def matrixFintype (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] (h : ℕ) :
    Fintype (V →ₗ[ZMod 2] Cube h) :=
  Fintype.ofInjective (fun L : V →ₗ[ZMod 2] Cube h => (L : V → Cube h)) DFunLike.coe_injective

abbrev Bit := ZMod 2

noncomputable def scalar {d : ℕ} (D : Finset (Cube d)) (w : Cube d) :
    normalSpace D w →ₗ[Bit] Module.Dual Bit (Cube d) where
  toFun f := (LinearMap.proj (R:=Bit) (φ:=fun _ : Fin 1 => Bit) 0).comp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem scalar_injective {d : ℕ} (D : Finset (Cube d)) (w : Cube d) : Function.Injective (scalar D w) := by
  intro f g eqn
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  funext j
  have jzero : j=0 := Subsingleton.elim _ _
  subst j
  exact congrArg (fun v : Module.Dual Bit (Cube d) => v x) eqn

noncomputable def evaluation {d : ℕ} (D : Finset (Cube d)) (w : Cube d) :
    Cube d →ₗ[Bit] Module.Dual Bit (normalSpace D w) :=
  (scalar D w).dualMap.comp (Module.Dual.eval Bit (Cube d))

theorem evaluation_onto {d : ℕ} (D : Finset (Cube d)) (w : Cube d) : Function.Surjective (evaluation D w) :=
  (LinearMap.dualMap_surjective_of_injective (scalar_injective D w)).comp (Module.evalEquiv Bit (Cube d)).surjective

noncomputable def evaluations {d : ℕ} (h : ℕ) (D : Finset (Cube d)) (w : Cube d) :
    (Fin h → Cube d) →ₗ[Bit] (normalSpace D w →ₗ[Bit] Cube h) where
  toFun a := LinearMap.pi fun j => evaluation D w (a j)
  map_add' a b := by
    apply LinearMap.ext
    intro f
    funext j
    change (evaluation D w (a j+b j)) f=_
    rw [map_add]
    rfl
  map_smul' c a := by
    apply LinearMap.ext
    intro f
    funext j
    change (evaluation D w (c • a j)) f=_
    rw [map_smul]
    rfl

theorem evaluations_apply {d h : ℕ} (D : Finset (Cube d)) (w : Cube d) (a : Fin h → Cube d)
    (f : normalSpace D w) (j : Fin h) : evaluations h D w a f j=f.val (a j) 0 := rfl

theorem evaluations_onto {d : ℕ} (h : ℕ) (D : Finset (Cube d)) (w : Cube d) : Function.Surjective (evaluations h D w) := by
  intro L
  let g (j : Fin h) := (LinearMap.proj (R:=Bit) (φ:=fun _ : Fin h => Bit) j).comp L
  choose a ha using fun j => evaluation_onto D w (g j)
  refine ⟨a,?_⟩
  apply LinearMap.ext
  intro f
  funext j
  exact congrArg (fun u : Module.Dual Bit (normalSpace D w) => u f) (ha j)

theorem original_signal {d h : ℕ} (D : Finset (Cube d)) (w : Cube d) (a : Fin h → Cube d) (f : normalSpace D w) :
    row D w a f=signal ↔ evaluations h D w (fun j => a j-w) f=fun _ => 1 := by
  constructor
  · intro e;funext j;exact congrFun (congrFun e j) 0
  · intro e;funext j i
    have iz : i=0 := Subsingleton.elim _ _
    subst i
    exact congrFun e j

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.scalar_injective
#print axioms Green51AdaptiveFlatIdentification.evaluation_onto
#print axioms Green51AdaptiveFlatIdentification.evaluations_apply
#print axioms Green51AdaptiveFlatIdentification.evaluations_onto
#print axioms Green51AdaptiveFlatIdentification.original_signal
