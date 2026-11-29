import Green51SquarefreeReadings

/-! # Every product of affine coordinate tests is linear in squarefree readings -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Module
open scoped Classical BigOperators

abbrev Box (n b : ℕ) := Index n b → ZMod 2

noncomputable def evaluation {n r b : ℕ} (size : r ≤ b) (c : Fin r → Option (Fin n) → ZMod 2) :
    Box n b →ₗ[ZMod 2] ZMod 2 :=
  ∑ f : Fin r → Option (Fin n), (∏ i, c i (f i)) • LinearMap.proj (supportIndex size f)

theorem expansion {n r b : ℕ} (size : r ≤ b) (c : Fin r → Option (Fin n) → ZMod 2)
    (x : Fin n → ZMod 2) :
    evaluation size c (reading (b:=b) x) = ∏ i, ∑ j, c i j * entry x j := by
  rw [Fintype.prod_sum]
  simp only [evaluation,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  apply sum_congr rfl
  intro f _
  rw [← product_reading size f x,prod_mul_distrib]

def formCoeffs {n : ℕ} (l : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (p : Fin n → ZMod 2) :
    Option (Fin n) → ZMod 2
  | none => 1 + l p
  | some j => l (Pi.single j 1)

theorem form_sum {n : ℕ} (l : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (p x : Fin n → ZMod 2) :
    ∑ j, formCoeffs l p j * entry x j = 1 + l p + l x := by
  rw [Fintype.sum_option]
  simp only [formCoeffs,entry,mul_one]
  congr 1
  have eq : ∑ j, (x j) • (Pi.single j (1 : ZMod 2)) = x := by
    funext i
    simp [Pi.single_apply,Finset.sum_apply,Pi.smul_apply]
  calc
    _ = ∑ j, l ((x j) • Pi.single j 1) := by simp [mul_comm]
    _ = l x := by rw [← map_sum,eq]

theorem flat_form {n b : ℕ} (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (non : S ≠ ⊥) (rank : n ≤ finrank (ZMod 2) S.direction + b) :
    ∃ L : Box n b →ₗ[ZMod 2] ZMod 2, ∀ x, L (reading x) ≠ 0 ↔ x ∈ S := by
  classical
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot S).mpr non
  let V := Fin n → ZMod 2
  let W := S.direction
  let r := finrank (ZMod 2) (V ⧸ W)
  have dim : r + finrank (ZMod 2) W = n := by simpa [r,V] using W.finrank_quotient_add_finrank
  have small : r ≤ b := by change n ≤ finrank (ZMod 2) W + b at rank; omega
  let e := (Module.finBasis (ZMod 2) (V ⧸ W)).equivFun
  let g : V →ₗ[ZMod 2] (Fin r → ZMod 2) := e.toLinearMap.comp W.mkQ
  let l (i : Fin r) : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp g
  refine ⟨evaluation small (fun i => formCoeffs (l i) p),fun x => ?_⟩
  rw [expansion]
  simp only [form_sum,Finset.prod_ne_zero_iff,mem_univ,true_implies]
  have bit : ∀ a b : ZMod 2, 1+a+b ≠ 0 ↔ a=b := by decide
  simp_rw [bit]
  change (∀ i, g p i = g x i) ↔ x ∈ S
  rw [← funext_iff]
  change e (W.mkQ p) = e (W.mkQ x) ↔ x ∈ S
  rw [e.injective.eq_iff,eq_comm]
  change ((Submodule.Quotient.mk x : V ⧸ W) = Submodule.Quotient.mk p) ↔ x ∈ S
  rw [Submodule.Quotient.eq]
  exact AffineSubspace.vsub_right_mem_direction_iff_mem hp _

end Green51PopularBlockers

#print axioms Green51PopularBlockers.Box
#print axioms Green51PopularBlockers.evaluation
#print axioms Green51PopularBlockers.expansion
#print axioms Green51PopularBlockers.formCoeffs
#print axioms Green51PopularBlockers.form_sum
#print axioms Green51PopularBlockers.flat_form
