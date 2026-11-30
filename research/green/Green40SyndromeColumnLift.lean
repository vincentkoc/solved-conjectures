import Green40OptimalRedundancy
import Mathlib.LinearAlgebra.Vandermonde

/-! # A finite-field lift of covering columns

This is a rectangular version of the QM1 concatenating construction of
Davydov, Giulietti, Marcugini and Pambianco (Corollary 2.4, arXiv:0904.3835).
The extra zero-labelled arms let every representation use exactly R tags.
-/

open Finset Matrix
open scoped Classical Matrix

namespace Green40SyndromeColumnLift

def Covers {I A : Type*} [AddCommMonoid A] (R : ℕ) (c : I → A) : Prop :=
  ∀ z, ∃ S : Finset I, S.card ≤ R ∧ ∑ i ∈ S, c i = z

private theorem interpolate {K : Type*} [Field K] {R : ℕ}
    (v : Fin R ↪ K) (w : Fin R → K) :
    ∃ x : Fin R → K, ∀ j, ∑ i, x i * v i ^ j.val = w j := by
  let M := Matrix.vandermonde (v : Fin R → K)
  have det : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr v.injective)
  refine ⟨w ᵥ* M⁻¹, ?_⟩
  have h : (w ᵥ* M⁻¹) ᵥ* M = w := by rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ det,Matrix.vecMul_one]
  exact congrFun h

private theorem padded {A I : Type*} [AddCommMonoid A] {R : ℕ} (c : I → A)
    (S : Finset I) (hs : S.card ≤ R) :
    ∃ a : Fin R ↪ I ⊕ Fin R, ∑ i, Sum.elim c (fun _ => 0) (a i) = ∑ j ∈ S, c j := by
  classical
  let D := (univ : Finset (Fin (R-S.card))).map (Fin.castLEEmb (Nat.sub_le R S.card))
  let U := S.disjSum D
  have cardU : Fintype.card U = R := by
    simp [U,D,Finset.card_disjSum,Nat.add_sub_of_le hs]
  let e := (Fintype.equivFinOfCardEq cardU).symm
  let a : Fin R ↪ I ⊕ Fin R := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨a, ?_⟩
  change ∑ i, Sum.elim c (fun _ => 0) (e i).val = _
  rw [e.sum_comp (fun j : U => Sum.elim c (fun _ => 0) j.val)]
  change ∑ j ∈ U.attach, Sum.elim c (fun _ => 0) j.val = _
  rw [Finset.sum_attach]
  simp [U,Finset.sum_disjSum]

theorem lift_columns {K A I : Type*} [Field K] [AddCommMonoid A] {R : ℕ}
    (c : I → A) (h : Covers R c) (tag : (I ⊕ Fin R) ↪ K) :
    Covers R (fun p : (I ⊕ Fin R) × K =>
      (Sum.elim c (fun _ => 0) p.1, fun j : Fin R => p.2 * tag p.1 ^ j.val)) := by
  classical
  rintro ⟨z,w⟩
  obtain ⟨S,hs,hz⟩ := h z
  obtain ⟨a,ha⟩ := padded c S hs
  obtain ⟨x,hx⟩ := interpolate (a.trans tag) w
  let b : Fin R ↪ (I ⊕ Fin R) × K := ⟨fun i => (a i,x i),fun i j eq => a.injective (congrArg Prod.fst eq)⟩
  refine ⟨univ.map b,by simp,?_⟩
  rw [Finset.sum_map]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    change (∑ i, Sum.elim c (fun _ : Fin R => 0) (a i)) = z
    exact ha.trans hz
  · funext j
    simp only [Prod.snd_sum,Finset.sum_apply]
    change (∑ i, x i * tag (a i) ^ j.val) = w j
    exact hx j

#print axioms lift_columns
end Green40SyndromeColumnLift
