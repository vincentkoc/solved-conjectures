import Erdos722MixedCircleRows
import Erdos722TwistedCircleResultant

/-! The resultant of an affine quadratic circle and a Suzuki–Tits circle
has degree exactly twice the Frobenius exponent plus four. -/
namespace Erdos722.OvoidSections
open Polynomial Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]

theorem degree_row_resultant (L Q A B : K[X]) (h : ℕ) (hl : L.natDegree≤1) (hq : Q.natDegree≤2)
    (ha : A.natDegree≤h) (hb : B.natDegree=h+2) : (rowResultant L Q A B).natDegree=2*h+4 := by
  have main : (B^2).natDegree=2*h+4 := by rw [natDegree_pow,hb];omega
  have e : (L*A).natDegree≤1+h := natDegree_mul_le.trans (Nat.add_le_add hl ha)
  have low : (L*A*B).natDegree≤(1+h)+(h+2) := natDegree_mul_le.trans (Nat.add_le_add e hb.le)
  have small : (Q*A^2).natDegree≤2+2*h :=
    natDegree_mul_le.trans (Nat.add_le_add hq (natDegree_pow_le_of_le _ ha))
  have a : (B^2-L*A*B).natDegree=2*h+4 := (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans main
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans a

theorem twisted_intersection [Fintype K] [CharP K 2] (t : ℕ) (a b c u v w : K)
    (S : Finset (K×K))
    (quad : ∀ z∈S,z.2^2=(z.1+b)*z.2+(z.1^2+(a*z.1+c)))
    (twist : ∀ z∈S,z.2^(2^t)=(z.1+v)*z.2+(z.1^(2^t+2)+(u*z.1+w))) :
    S.card≤2*2^t+4 := by
  let h := 2^t
  let L : K[X] := X+C b
  let Q : K[X] := X^2+(C a*X+C c)
  let P : K[X] := X^(h+2)+(C u*X+C w)
  have hp : 0<h := Nat.two_pow_pos _
  have hl : L.natDegree≤1 := (natDegree_X_add_C _).le
  have hq : Q.natDegree≤2 := square_poly_degree a c
  obtain ⟨A,B,ha,hb,reduce⟩ := power_on_quadratic L Q hl hq t
  let D := A-(X+C v)
  let E := P-B
  have dD : D.natDegree≤h := by
    simpa only [D,h,max_self] using (natDegree_sub_le_of_le (ha.trans (Nat.sub_le ..)) ((natDegree_X_add_C v).le.trans hp))
  have lead : P.natDegree=h+2 := by
    dsimp [P]
    apply (natDegree_add_eq_left_of_natDegree_lt ?_).trans (natDegree_X_pow _)
    rw [natDegree_X_pow]
    exact (affine_poly_degree u w).trans_lt (by omega)
  have dE : E.natDegree=h+2 :=
    (natDegree_sub_eq_left_of_natDegree_lt (hb.trans_lt (by change h<P.natDegree;omega))).trans lead
  have deg := degree_row_resultant L Q D E h hl hq dD dE
  have nz : rowResultant L Q D E≠0 := by intro eq;rw [eq,natDegree_zero] at deg;omega
  have qv (z : K×K) (hz : z∈S) : z.2^2=L.eval z.1*z.2+Q.eval z.1 := by simpa [L,Q] using quad z hz
  apply (common_rows L Q D E nz S qv ?_).trans deg.le
  intro z hz
  have red := reduce z.1 z.2 (qv z hz)
  have eq := twist z hz
  simp only [D,E,P,eval_sub,eval_add,eval_pow,eval_X,eval_C,eval_mul]
  dsimp [h]
  linear_combination eq-red

#print axioms degree_row_resultant
#print axioms twisted_intersection
end Erdos722.OvoidSections
