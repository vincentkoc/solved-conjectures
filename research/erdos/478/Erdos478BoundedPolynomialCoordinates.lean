import Erdos478PolynomialEndpointDegrees
import Erdos478AffineBoxPrimeWeight

/-! Integer polynomials encoded by their bounded coefficient vectors, with the same evaluation in every residue field. -/
namespace Erdos478.PolynomialErasures
open Polynomial Finset
noncomputable section

def coefficientsPoly {d : ℕ} (a : Fin (d+1) → ℤ) : ℤ[X] := ∑ i,C (a i)*X^i.val

def coordinateValue {R : Type*} [CommRing R] {d : ℕ} (a : Fin (d+1) → ℤ) (x : R) : R :=
  ∑ i,(a i:R)*x^i.val

theorem map_coordinateValue {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} (a : Fin (d+1) → ℤ) (x : R) :
    φ (coordinateValue a x)=coordinateValue a (φ x) := by
  simp [coordinateValue]

theorem coordinate_aeval {R : Type*} [CommRing R] [Algebra ℚ R] {d : ℕ}
    (a : Fin (d+1) → ℤ) (x : R) :
    aeval x ((coefficientsPoly a).map (Int.castRingHom ℚ))=coordinateValue a x := by
  simp [coefficientsPoly,coordinateValue,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow]

theorem coefficientsPoly_degree {d : ℕ} (a : Fin (d+1) → ℤ) : (coefficientsPoly a).natDegree≤d := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le ..).trans (Nat.le_of_lt_succ i.isLt)

theorem coefficient_vector_count (d H : ℕ) : (AffineEndpointSets.weightsBox (d+1) H).card=(2*H+1)^(d+1) := by
  rw [AffineEndpointSets.weightsBox,Fintype.card_piFinset_const,Int.card_Icc]
  congr 1;omega

#print axioms coefficientsPoly
#print axioms coordinateValue
#print axioms map_coordinateValue
#print axioms coordinate_aeval
#print axioms coefficientsPoly_degree
#print axioms coefficient_vector_count
end
end Erdos478.PolynomialErasures
