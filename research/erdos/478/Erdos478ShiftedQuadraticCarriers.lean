import Erdos478PolynomialErasureCapacity

/-! A concrete family of shifted quadratic preimages with a moving integer coefficient. -/
namespace Erdos478.PolynomialErasures
open Polynomial Finset
open scoped Pointwise Classical
noncomputable section

def quadraticCoordinates (t : ℤ) : Fin 3 → ℤ := ![t,1,1]

theorem quadratic_coordinate_value {R : Type*} [CommRing R] (t : ℤ) (x : R) :
    coordinateValue (d:=2) (quadraticCoordinates t) x=x^2+x+(t:R) := by
  simp [coordinateValue,quadraticCoordinates,Fin.sum_univ_three]
  ring

theorem quadratic_coordinate_degree (t : ℤ) : (coefficientsPoly (d:=2) (quadraticCoordinates t)).natDegree=2 := by
  have coeff : (coefficientsPoly (d:=2) (quadraticCoordinates t)).coeff 2=1 := by
    simp [coefficientsPoly,quadraticCoordinates,Fin.sum_univ_three,coeff_X_pow]
    change (C t).coeff 2+(X : ℤ[X]).coeff 2=0
    rw [coeff_C,coeff_X]
    norm_num
  apply le_antisymm (coefficientsPoly_degree _)
  exact le_natDegree_of_ne_zero (coeff ▸ (by decide : (1:ℤ)≠0))

theorem quadratic_carrier {p K m h : ℕ} (pp : 0<p) (t : ℤ) (small : t.natAbs^h≤p)
    (C : Finset (ZMod p)) (dbl : (C+C).card≤K*C.card ∨ (C*C).card≤K*C.card) (size : C.card^(m+1)≤p^m)
    (W : Finset ℕ) (inside : ∀ i∈W,(i:ZMod p)^2+i+(t:ZMod p)∈C) : PolynomialCarrier p K m 2 1 h W := by
  refine ⟨quadraticCoordinates t,C,by rw [quadratic_coordinate_degree];decide,?_,dbl,size,?_⟩
  · intro j
    fin_cases j <;> simp [quadraticCoordinates,small,show 1≤p by omega]
  · simpa only [quadratic_coordinate_value] using inside

#print axioms quadraticCoordinates
#print axioms quadratic_coordinate_value
#print axioms quadratic_coordinate_degree
#print axioms quadratic_carrier
end
end Erdos478.PolynomialErasures
