import Erdos722SuzukiFieldPowers

/-! Reduction of a power of Frobenius modulo the quadratic equation of
a classical circle. The coefficients retain explicit degree bounds. -/
namespace Erdos722.OvoidSections
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K] [CharP K 2]

theorem power_on_quadratic (L Q : K[X]) (hl : L.natDegree≤1) (hq : Q.natDegree≤2) (t : ℕ) :
    ∃ A B : K[X],A.natDegree≤2^t-1 ∧ B.natDegree≤2^t ∧
    ∀ x y : K,y^2=L.eval x*y+Q.eval x → y^(2^t)=A.eval x*y+B.eval x := by
  induction t with
  | zero => exact ⟨1,0,by simp,by simp,by simp⟩
  | succ t prev =>
    obtain ⟨A,B,ha,hb,eq⟩ := prev
    let U := A^2*L
    let V := A^2*Q+B^2
    have pos : 0 < 2^t := Nat.two_pow_pos _
    have degA : (A^2).natDegree≤2*(2^t-1) := natDegree_pow_le.trans (Nat.mul_le_mul_left _ ha)
    have degB : (B^2).natDegree≤2*2^t := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)
    have degU : U.natDegree≤2*(2^t-1)+1 := natDegree_mul_le.trans (Nat.add_le_add degA hl)
    have degV : V.natDegree≤2*2^t := natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans ((Nat.add_le_add degA hq).trans (by omega))) degB
    refine ⟨U,V,by rw [pow_succ];omega,by rw [pow_succ];omega,?_⟩
    intro x y quad
    rw [pow_succ, pow_mul,eq x y quad]
    simp only [U,V,eval_add,eval_mul,eval_pow]
    calc
      _ = (A.eval x)^2*y^2+(B.eval x)^2 := by ring_nf; reduce_mod_char!
      _ = _ := by rw [quad];ring

omit [CharP K 2] in
theorem affine_poly_degree (u c : K) : (C u*X+C c).natDegree≤1 := by
  apply natDegree_add_le_of_degree_le _ (by simp)
  exact natDegree_mul_le.trans (by simp)

omit [CharP K 2] in
theorem square_poly_degree (u c : K) : (X^2+(C u*X+C c)).natDegree≤2 :=
  natDegree_add_le_of_degree_le (by simp) ((affine_poly_degree u c).trans (by decide))

#print axioms power_on_quadratic
#print axioms affine_poly_degree
#print axioms square_poly_degree
end Erdos722.OvoidSections
