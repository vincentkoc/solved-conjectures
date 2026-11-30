import Mathlib

/-! # Degree-bounded norm forms over the ternary field -/

namespace Green17FiniteFieldNormForms

open Finset MvPolynomial Matrix Module

variable {ι : Type*} {k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 3) K]
variable (b : Basis (Fin k) (ZMod 3) K) (L : Fin k → MvPolynomial ι (ZMod 3))

noncomputable def matrix : Matrix (Fin k) (Fin k) (MvPolynomial ι (ZMod 3)) :=
  fun i j => ∑ s, C ((Algebra.leftMulMatrix b (b s)) i j) * L s

noncomputable def form : MvPolynomial ι (ZMod 3) := (matrix b L).det

theorem degree_bound (h : ∀ j, (L j).totalDegree ≤ 1) : (form b L).totalDegree ≤ k := by
  classical
  have ent (i j) : ((matrix b L) i j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro s _
    exact (totalDegree_mul ..).trans (by simpa using h s)
  rw [form,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  have c : (((σ.sign:ℤ) : MvPolynomial ι (ZMod 3))) = C ((σ.sign:ℤ) : ZMod 3) := by simp
  rw [c]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, 1 := sum_le_sum (fun i _ => ent (σ i) i)
    _ = _ := by simp

theorem evaluation (v : ι → ZMod 3) :
    eval v (form b L)=Algebra.norm (ZMod 3) (∑ j, eval v (L j) • b j) := by
  classical
  rw [form,RingHom.map_det,Algebra.norm_eq_matrix_det b]
  apply congrArg Matrix.det
  ext i j
  simp [matrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem zero_iff (v : ι → ZMod 3) :
    eval v (form b L)=0 ↔ ∀ j, eval v (L j)=0 := by
  classical
  let _ : Module.Finite (ZMod 3) K := Module.Finite.of_basis b
  rw [evaluation,Algebra.norm_eq_zero_iff]
  constructor
  · intro h j
    have a := congrArg (fun z : K => b.equivFun z j) h
    simpa [Finset.sum_apply,Finsupp.single_apply] using a
  · intro h
    simp [h]

theorem negate (v : ι → ZMod 3) (h : ∀ j, eval (-v) (L j) = -eval v (L j)) :
    eval (-v) (form b L)=(-1:ZMod 3)^k*eval v (form b L) := by
  rw [evaluation,evaluation]
  simp only [h,neg_smul,sum_neg_distrib]
  rw [show -(∑ j, eval v (L j) • b j) = algebraMap (ZMod 3) K (-1)*(∑ j, eval v (L j) • b j) by simp,
    map_mul,Algebra.norm_algebraMap_of_basis b]
  simp

end Green17FiniteFieldNormForms

#print axioms Green17FiniteFieldNormForms.matrix
#print axioms Green17FiniteFieldNormForms.form
#print axioms Green17FiniteFieldNormForms.degree_bound
#print axioms Green17FiniteFieldNormForms.evaluation
#print axioms Green17FiniteFieldNormForms.zero_iff
#print axioms Green17FiniteFieldNormForms.negate
