import Erdos478SuccessiveSubfieldIndependence

/-! Two separated rows of reciprocals cannot admit the same pole parameter in characteristic zero. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial IntermediateField
noncomputable section

theorem separated_rows_no_common_root {K : Type*} [Field K] [NumberField K] {s n : ℕ}
    (a : Fin s → ℤ) (b : Fin n → ℤ) (x : Fin s → K) (y : Fin n → K)
    (E : Fin n → IntermediateField ℚ K) (first : ∀ j i,x i∈E j)
    (prior : ∀ i j,i<j → y i∈E j) (large : ∀ j,s+1 < (minpoly (E j) (y j)).natDegree)
    (distinct : Function.Injective x) (na : a≠0) (nb : b≠0) (t : K)
    (root : (X * numerator a x).eval t = 0) : (numerator b y).eval t ≠ 0 := by
  let T (j : Fin n) := (E j)⟮t⟯
  have tmem (j) : t∈T j := mem_adjoin_simple_self _ _
  have yout (j) : y j∉T j := by
    let xx (i : Fin s) : E j := ⟨x i,first j i⟩
    have inj : Function.Injective xx := fun i l eq => distinct (congrArg Subtype.val eq)
    have small := parameter_degree a xx inj na t root
    exact outside_parameter_field t (y j) (small.trans_lt (large j))
  have noPole (i) : t + y i ≠ 0 := by
    intro zero
    have eq : y i = -t := by linear_combination zero
    exact yout i (eq ▸ (T i).neg_mem (tmem i))
  have fresh (j) : (t+y j)⁻¹ ∉ (T j).toSubfield := by
    intro inside
    have back := (T j).sub_mem ((T j).inv_mem inside) (tmem j)
    exact yout j (by simpa using back)
  have earlier (i j) (lt : i<j) : (t+y i)⁻¹∈(T j).toSubfield := by
    have h : y i∈T j := (T j).algebraMap_mem (⟨y i,prior _ _ lt⟩ : E j)
    exact (T j).inv_mem ((T j).add_mem (tmem _) h)
  have h := independent_over_preceding_subfields (fun j => (t+y j)⁻¹)
    (fun j => (T j).toSubfield) earlier fresh b nb
  rw [cleared_reciprocals b y t noPole]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => noPole i) (by simpa [div_eq_mul_inv] using h)

#print axioms separated_rows_no_common_root
end
end Erdos478.ProjectiveErasures
