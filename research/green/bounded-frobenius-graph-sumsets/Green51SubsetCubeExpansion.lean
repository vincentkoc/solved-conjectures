import Green51TraceCubeProducts

/-! # Expansion of additive cube differences over subsets of the directions -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K]

theorem cube_flags (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum f s h x = ∑ b : Fin s → Bool, f (x + ∑ i,if b i then h i else 0) := by
  classical
  induction s generalizing x with
  | zero => simp [cubeSum]
  | succ s ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => Bool))
      (fun b => f (x + ∑ i,if b i then h i else 0)),Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      Bool.false_eq_true,ite_false,ite_true,zero_add,Fin.tail,cubeSum,ih]
    abel_nf

noncomputable def flags (I : Type*) [Fintype I] [DecidableEq I] : Finset I ≃ (I → Bool) where
  toFun T i := decide (i ∈ T)
  invFun b := univ.filter (fun i => b i)
  left_inv T := by ext i; simp
  right_inv b := by funext i; simp

theorem cube_subsets (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum f s h x = ∑ T : Finset (Fin s), f (x + ∑ i∈T,h i) := by
  classical
  rw [cube_flags,←Equiv.sum_comp (flags (Fin s)) (fun b => f (x + ∑ i,if b i then h i else 0))]
  apply sum_congr rfl
  intro T _
  congr 2
  simp only [flags,Equiv.coe_fn_mk,decide_eq_true_eq,←sum_filter]
  simp

theorem trace_product [Algebra F K] [CharP K 2] [Fintype K] (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeProduct (fun y => additive (f y)) s h x = additive (cubeSum f s h x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeProduct,cubeSum,ih,additive_sum]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.cube_flags
#print axioms Green51ReducedTrace.cube_subsets
#print axioms Green51ReducedTrace.trace_product
