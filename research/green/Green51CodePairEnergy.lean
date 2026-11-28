import Green51AffineCodeOrbits
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # The second moment of pair incidences in eight-point relations -/

open Finset Green50Downsets Green50Sharp
open scoped Classical
namespace Green51AffineCodeOrbits
local notation "F" => ZMod 2
variable {n : ℕ}

private noncomputable def hits (C : Submodule F (Cube n)) (i j : Fin n) : ℕ :=
  Nat.card {z : C // (supp z.val).card = 8 ∧ z.val i ≠ 0 ∧ z.val j ≠ 0}

/-- The ordered sum of squared octad incidences over pairs of distinct coordinates. -/
noncomputable def energy (C : Submodule F (Cube n)) : ℕ :=
  ∑ i, ∑ j, if i=j then 0 else (hits C i j)^2

private theorem supp_reindex (σ : Equiv.Perm (Fin n)) (z : Cube n) :
    supp (fun i => z (σ i)) = (supp z).image σ.symm := by
  ext i
  simp only [supp,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro nz
    exact ⟨σ i,nz,σ.symm_apply_apply i⟩
  · rintro ⟨j,h,rfl⟩
    simpa using h

private noncomputable def moveWords (C D : Submodule F (Cube n)) (σ : Equiv.Perm (Fin n))
    (rel : ∀ z : Cube n, z∈C ↔ (fun i => z (σ i))∈D) : C ≃ D where
  toFun z := ⟨_,(rel _).mp z.property⟩
  invFun z := ⟨fun i => z.val (σ.symm i),(rel _).mpr (by simpa using z.property)⟩
  left_inv z := Subtype.ext (funext (fun i => by change z.val (σ (σ.symm i)) = z.val i; simp))
  right_inv z := Subtype.ext (funext (fun i => by change z.val (σ.symm (σ i)) = z.val i; simp))

theorem energy_eq {C D : Submodule F (Cube n)} (eq : Equivalent C D) : energy C=energy D := by
  classical
  obtain ⟨σ,rel⟩ := eq
  let e := moveWords C D σ rel
  have counts (i j : Fin n) : hits C (σ i) (σ j) = hits D i j := by
    apply Nat.card_congr
    refine e.subtypeEquiv (fun z => ?_)
    change ((supp z.val).card = 8 ∧ z.val (σ i) ≠ 0 ∧ z.val (σ j) ≠ 0) ↔
      ((supp (fun k => z.val (σ k))).card = 8 ∧ z.val (σ i) ≠ 0 ∧ z.val (σ j) ≠ 0)
    rw [supp_reindex,card_image_of_injective _ σ.symm.injective]
  let weight (P : Submodule F (Cube n)) (i j : Fin n) :=
    if i=j then 0 else (hits P i j)^2
  have same (i j : Fin n) : weight C (σ i) (σ j)=weight D i j := by
    simp [weight,counts]
  change (∑ i,∑ j,weight C i j) = ∑ i,∑ j,weight D i j
  rw [←Equiv.sum_comp σ (fun i => ∑ j,weight C i j)]
  apply sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp σ (weight C (σ i))]
  exact sum_congr rfl (fun j _ => same i j)

theorem formula {I : Type*} [Fintype I] (C : Submodule F (Cube n)) (e : I ≃ C) :
    energy C = ∑ i, ∑ j, if i=j then 0 else
      (univ.filter (fun u : I => (supp (e u).val).card=8 ∧ (e u).val i≠0 ∧ (e u).val j≠0)).card^2 := by
  classical
  have count (i j : Fin n) : hits C i j =
      (univ.filter (fun u : I => (supp (e u).val).card=8 ∧ (e u).val i≠0 ∧ (e u).val j≠0)).card := by
    let pred (z : C) := (supp z.val).card=8 ∧ z.val i≠0 ∧ z.val j≠0
    let m := e.subtypeEquiv (p:=fun u => pred (e u)) (q:=pred) (fun _ => Iff.rfl)
    rw [hits,←Nat.card_congr m,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [energy,count]

end Green51AffineCodeOrbits
#print axioms Green51AffineCodeOrbits.energy_eq
#print axioms Green51AffineCodeOrbits.formula
