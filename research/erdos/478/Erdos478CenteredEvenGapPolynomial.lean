import Erdos478EvenGapRadicands
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! The polynomial of the squared, centered roots of an even factorial gap. -/
namespace Erdos478.EvenGapPolynomial
open Finset Polynomial EvenGapRadicand
noncomputable section

def factors (F : Type*) [CommRing F] (r : ℕ) : F[X] :=
  ∏ i∈range r, (X-C ((2*(i:F)+1)^2))

def half (F : Type*) [CommRing F] (r : ℕ) : F[X] := factors F r-C (4^r)

theorem half_degree (F : Type*) [CommRing F] [Nontrivial F] {r : ℕ} (pos : 0<r) :
    (half F r).IsMonicOfDegree r := by
  have h (i : ℕ) : (X-C ((2*(i:F)+1)^2)).Monic := monic_X_sub_C _
  have mon : (factors F r).Monic := monic_prod_of_monic _ _ (fun i _ => h i)
  have deg : (factors F r).natDegree=r := by
    rw [factors,natDegree_prod_of_monic _ _ (fun i _ => h i)]
    simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]
  have lt : (C ((4:F)^r)).natDegree < (factors F r).natDegree := by rwa [natDegree_C,deg]
  exact ⟨(natDegree_sub_eq_left_of_natDegree_lt lt).trans deg,mon.sub_of_left (degree_lt_degree lt)⟩

theorem map_half {F K : Type*} [CommRing F] [CommRing K] (i : F →+* K) (r : ℕ) :
    (half F r).map i=half K r := by
  simp [half,factors,Polynomial.map_prod,Polynomial.map_sub,map_ofNat]

theorem signed_constant (F : Type*) [Field F] {r : ℕ} (odd : Odd r) :
    (-1:F)^r*(half F r).coeff 0=(radicand r:F) := by
  have prod : (∏ i∈range r, (2*(i:F)+1))=(oddProduct r:F) := by
    simp [oddProduct,Nat.cast_prod]
  rw [coeff_zero_eq_eval_zero]
  simp only [half,factors,eval_sub,eval_C,eval_prod,eval_X,zero_sub]
  rw [prod_neg,card_range,odd.neg_one_pow,Finset.prod_pow,prod]
  simp [radicand]
  ring

private theorem centered_product {F : Type*} [Field F] (r : ℕ) (x : F) :
    (factors F r).eval ((2*x-(2*(r:F)-1))^2) =
      4^r*(descPochhammer F (2*r)).eval x := by
  induction r generalizing x with
  | zero => simp [factors]
  | succ r ih =>
    have fac : factors F (r+1) = factors F r * (X-C ((2*(r:F)+1)^2)) :=
      prod_range_succ _ _
    rw [fac,eval_mul,eval_sub,eval_X,eval_C,Nat.cast_succ]
    have shift : 2*x-(2*((r:F)+1)-1)=2*(x-1)-(2*(r:F)-1) := by ring
    rw [shift,ih]
    rw [show 2*(r+1)=2*r+1+1 by omega,descPochhammer_succ_right,descPochhammer_succ_left]
    rw [show ((2*r+1:ℕ):F[X])=C ((2*r+1:ℕ):F) from (map_natCast C _).symm]
    simp only [eval_mul,eval_comp,eval_X,eval_sub,eval_one,eval_C,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,pow_succ]
    ring

theorem transform {F : Type*} [Field F] (r : ℕ) (x : F) :
    (half F r).eval ((2*x-(2*(r:F)-1))^2) =
      4^r*((descPochhammer F (2*r)).eval x-1) := by
  rw [half,eval_sub,eval_C,centered_product]
  ring

#print axioms half_degree
#print axioms signed_constant
#print axioms transform
end
end Erdos478.EvenGapPolynomial
