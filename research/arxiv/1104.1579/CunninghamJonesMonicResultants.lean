import CunninghamJonesIntegralLocalFactors

/-! Resultants of monic factors in a product and its derivative. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial
variable {R : Type*} [CommRing R]

theorem monic_padding {A : R[X]} (a : A.Monic) (B : R[X]) {n : ℕ} (hn : B.natDegree≤n) :
    A.resultant B A.natDegree n=A.resultant B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,a.coeff_natDegree,one_pow,one_mul]

theorem monic_res_add {A : R[X]} (a : A.Monic) (B C : R[X]) :
    A.resultant (B+A*C)=A.resultant B := by
  let n := (B+A*C).natDegree+B.natDegree+C.natDegree+A.natDegree
  rw [←monic_padding a (B+A*C) (n:=n) (by dsimp [n];omega),
    ←monic_padding a B (n:=n) (by dsimp [n];omega)]
  exact resultant_add_mul_right _ _ _ _ _ (by dsimp [n];omega) le_rfl

theorem monic_res_mul {A : R[X]} (a : A.Monic) (B C : R[X]) :
    A.resultant (B*C)=A.resultant B*A.resultant C := by
  rw [←monic_padding a (B*C) (natDegree_mul_le ..)]
  exact resultant_mul_right _ _ _ _ le_rfl

theorem monic_res_prod {ι : Type*} {A : R[X]} (a : A.Monic) (s : Finset ι) (F : ι→R[X]) :
    A.resultant (∏ i∈s,F i)=∏ i∈s,A.resultant (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi,prod_insert hi,monic_res_mul a,ih]

theorem cross_derivative_dvd {A : R[X]} (a : A.Monic) (B : R[X]) :
    A.resultant B ∣ A.resultant (A*B).derivative := by
  rw [derivative_mul,monic_res_add a,monic_res_mul a]
  exact dvd_mul_left ..

theorem cross_row_dvd {ι : Type*} [DecidableEq ι] (F : ι→R[X]) (s : Finset ι) {i : ι}
    (mem : i∈s) (a : (F i).Monic) (Q : R[X]) :
    (∏ k∈s.erase i,(F i).resultant (F k)) ∣ (F i).resultant ((∏ k∈s,F k)*Q).derivative := by
  rw [←monic_res_prod a,←mul_prod_erase s F mem,mul_assoc]
  exact (dvd_mul_right _ ((F i).resultant Q) |>.trans <| by
    rw [←monic_res_mul a]
    exact cross_derivative_dvd a _)

#print axioms monic_res_add
#print axioms monic_res_mul
#print axioms cross_row_dvd
end CunninghamChain.JonesFactorCounting
