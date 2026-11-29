import Mathlib

/-! # Uniform counts on prescribed coordinates of a binary linear map -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2
abbrev Cube (n : ℕ) := Fin n → ZMod 2

def coordinate_map {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (P : Finset J) :
    Cube n →ₗ[F] (P → F) := LinearMap.pi fun j => a j.val

def independent_readings {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (D : ℕ) : Prop :=
  ∀ P : Finset J, P.card ≤ D → Function.Surjective (coordinate_map a P)

def cylinder {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (P : Finset J) (c : J → F) :
    Finset (Cube n) := by
  classical
  exact univ.filter fun x => ∀ j ∈ P, a j x = c j

theorem rank_budget {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (P : Finset J)
    (onto : Function.Surjective (coordinate_map a P)) :
    P.card + Module.finrank F (coordinate_map a P).ker = n := by
  classical
  have rank := (coordinate_map a P).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr onto,finrank_top,show Module.finrank F (P → F) = P.card by simp,
    show Module.finrank F (Cube n) = n by simp [Cube]] at rank

theorem cylinder_count {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (P : Finset J)
    (onto : Function.Surjective (coordinate_map a P)) (c : J → F) :
    (cylinder a P c).card = 2^(n-P.card) := by
  classical
  let L := coordinate_map a P
  let y : P → F := fun j => c j
  let e : {x : Cube n // L x=y} ≃ L.ker :=
    AddMonoidHom.fiberEquivKerOfSurjective (f:=L.toAddMonoidHom) onto y
  have eqn : cylinder a P c = univ.filter fun x => L x=y := by
    ext x
    simp only [cylinder,mem_filter,mem_univ,true_and]
    exact ⟨fun h => funext fun j => h j.val j.property,fun h j hj => congrFun h ⟨j,hj⟩⟩
  have count := Fintype.card_congr e
  rw [Fintype.card_subtype] at count
  have rank := rank_budget a P onto
  rw [eqn,count,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  congr 1
  change P.card + Module.finrank F L.ker = n at rank
  omega

end Green53BasisHoles

#print axioms Green53BasisHoles.coordinate_map
#print axioms Green53BasisHoles.cylinder
#print axioms Green53BasisHoles.independent_readings
#print axioms Green53BasisHoles.cylinder_count
#print axioms Green53BasisHoles.rank_budget
