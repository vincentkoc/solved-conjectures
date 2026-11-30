import Erdos478QuadraticValueOutside
import Erdos478QuadraticPencilMinor

/-! Independence of quadratic pencil values with coefficients in every preceding field. -/
namespace Erdos478.QuadraticPencils
open Finset
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]

theorem triangular_pencil_relation {s : ℕ} (y : Fin s → K)
    (E : Fin s → IntermediateField ℚ K) (prior : ∀ i j,i<j → y i∈E j)
    (degree : ∀ j,2<(minpoly (E j) (y j)).natDegree) {a b : K}
    (coeff : ∀ j,a∈E j ∧ b∈E j) (nonconstant : a≠0 ∨ b≠0) (u : Fin s → ℤ)
    (rel : ∑ i,(u i : K)*(a*(y i)^2+b*y i)=0) : u=0 := by
  classical
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  induction s with
  | zero => exact Subsingleton.elim _ _
  | succ s ih =>
    let l := Fin.last s
    let S := ∑ i : Fin s,(u i.castSucc : K)*(a*(y i.castSucc)^2+b*y i.castSucc)
    have inside : S∈E l := (E l).sum_mem fun i _ => (E l).mul_mem ((E l).intCast_mem _) <|
      (E l).add_mem ((E l).mul_mem (coeff l).1 (pow_mem (prior _ _ (Fin.castSucc_lt_last i)) 2))
        ((E l).mul_mem (coeff l).2 (prior _ _ (Fin.castSucc_lt_last i)))
    rw [Fin.sum_univ_castSucc] at rel
    change S+(u l : K)*(a*(y l)^2+b*y l)=0 at rel
    have last : u l=0 := by
      by_contra hn
      have nz : (u l : K)≠0 := by exact_mod_cast hn
      have eq : a*(y l)^2+b*y l= -S/(u l : K) := by
        apply (eq_div_iff nz).mpr
        linear_combination rel
      exact quadratic_value_outside (E l) (degree l) (coeff l).1 (coeff l).2 nonconstant
        (eq ▸ (E l).div_mem ((E l).neg_mem inside) ((E l).intCast_mem _))
    rw [last,Int.cast_zero,zero_mul,add_zero] at rel
    have pre := ih (fun i => y i.castSucc) (fun i => E i.castSucc)
      (fun i j h => prior _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun i => degree _)
      (fun i => coeff _) (fun i => u i.castSucc) rel
    exact funext (Fin.lastCases last (fun i => congrFun pre i))

#print axioms triangular_pencil_relation
end
end Erdos478.QuadraticPencils
