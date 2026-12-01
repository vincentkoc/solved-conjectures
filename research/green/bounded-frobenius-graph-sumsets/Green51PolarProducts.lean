import Green51SubsetCubeExpansion
import Green51PolarSurjectionSum

/-! # Mixed differences of products of additive maps -/

open scoped Pointwise

open Finset Fintype Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K J : Type*} [Field K] [CharP K 2] [Fintype J] [DecidableEq J]

theorem choice_value {s : ℕ} (T : Finset (Fin s)) (g : K →+ K) (h : Fin s → K) (x : K) :
    (∑ i∈choices T, Option.elim i (g x) (fun j => g (h j))) = g (x + ∑ j∈T,h j) := by
  classical
  have inj : Set.InjOn (@some (Fin s)) (T : Set (Fin s)) := fun _ _ _ _ eq => Option.some.inj eq
  simp [choices,Finset.sum_image inj,map_sum]

theorem cube_product_faces (g : J → K →+ K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => ∏ j,g j y) s h x =
      ∑ T : Finset (Fin s), ∏ j, ∑ i∈choices T, Option.elim i (g j x) (fun a => g j (h a)) := by
  rw [cube_subsets]
  simp_rw [choice_value]

theorem short_product (g : J → K →+ K) {s : ℕ} (small : Fintype.card J < s) (h : Fin s → K) (x : K) :
    cubeSum (fun y => ∏ j,g j y) s h x = 0 := by
  rw [cube_product_faces]
  apply vanishing_assignment_sum
  simpa using small

theorem full_product (g : J → K →+ K) {s : ℕ} (same : Fintype.card J = s) (h : Fin s → K) (x : K) :
    cubeSum (fun y => ∏ j,g j y) s h x = ∑ e : J ≃ Fin s, ∏ j,g j (h (e j)) := by
  rw [cube_product_faces]
  exact bijection_sum (fun j i => Option.elim i (g j x) (fun a => g j (h a))) (by simpa using same)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.choice_value
#print axioms Green51ReducedTrace.cube_product_faces
#print axioms Green51ReducedTrace.short_product
#print axioms Green51ReducedTrace.full_product
