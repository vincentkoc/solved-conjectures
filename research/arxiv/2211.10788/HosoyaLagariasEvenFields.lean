import HosoyaEvenCyclotomicDegree
import HosoyaRadicalTorusIdentification

/-! Comparison with the radical generators of Moree and Stevenhagen,
Lemma 4.1, at equal exponents. -/
namespace Arxiv.«2211.10788».HosoyaEvenRadicals
open Polynomial HosoyaRadicalClasses
noncomputable section

def lagariasRootQuotient : Golden := -phi^2
def lagariasInitialQuotient : Golden := (1-3*phi)^2/(-11)

theorem quotient_coordinates :
    lagariasRootQuotient=A⁻¹ ∧ lagariasInitialQuotient=(A*B)⁻¹ := by
  obtain ⟨ar,bq⟩ := lagarias_coordinates
  exact ⟨inv_eq_of_mul_eq_one_right ar |>.symm,
    (inv_eq_of_mul_eq_one_right (show (A*B)*lagariasInitialQuotient=1 by
      rw [mul_assoc,lagariasInitialQuotient,bq,ar])).symm⟩

/-- The exact power relation in the paper's coordinates changes the first
half exponent from i to i+j. The two rational square classes suffice. -/
theorem lagarias_power_criterion {E : Type*} [Field E] [CharZero E] [Algebra ℚ E] [Algebra Golden E]
    [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0 < m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) (i j : ℕ) :
    (∃ z : E,z^(2*m)=algebraMap Golden E (lagariasRootQuotient^i*lagariasInitialQuotient^j)) ↔
    ∃ u v : ℕ,i+j=m*u ∧ j=m*v ∧ ∃ y : E,y^2=(-1)^u*(11:E)^v := by
  rw [←square_class_criterion hm prim]
  have eq : lagariasRootQuotient^i*lagariasInitialQuotient^j=(A^(i+j)*B^j)⁻¹ := by
    rw [quotient_coordinates.1,quotient_coordinates.2,inv_pow,inv_pow,mul_pow,pow_add]
    simp only [mul_inv_rev]
    ring
  rw [eq,map_inv₀]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z⁻¹,by rw [inv_pow,hz,inv_inv]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z⁻¹,by rw [inv_pow,hz]⟩

/-- The relative degree of the field F_(n,1) of the Lagarias sequence,
over a rational abelian base containing the required cyclotomic level. -/
theorem lagarias_field_degree {E : Type*} [Field E] [CharZero E] [Algebra ℚ E] [Algebra Golden E]
    [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0 < m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) (dv : 44∣2*m) :
    let f := algebraMap Golden E
    Module.finrank E ((X^(2*m)-C (f lagariasRootQuotient))*
      (X^(2*m)-C (f lagariasInitialQuotient))).SplittingField=m^2 := by
  let f := algebraMap Golden E
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  have na : A≠0 := fun h => wa (by rw [h,map_zero])
  have nb : B≠0 := fun h => wb (by rw [h,map_zero])
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := radical_squares (E:=E) (by omega : 0<2*m) dv prim
  apply square_pair_degree hm prim (u:=u⁻¹) (v:=(u*v)⁻¹)
  · rw [quotient_coordinates.1,map_inv₀];exact inv_ne_zero ((_root_.map_ne_zero _).mpr na)
  · rw [quotient_coordinates.2,map_inv₀];exact inv_ne_zero ((_root_.map_ne_zero _).mpr (mul_ne_zero na nb))
  · rw [inv_pow,hu,quotient_coordinates.1,map_inv₀]
  · rw [inv_pow,mul_pow,hu,hv,quotient_coordinates.2,map_inv₀,map_mul]
  · intro i j h
    obtain ⟨u,v,hu,hv,_⟩ := (lagarias_power_criterion hm prim i j).mp (by simpa only [map_mul,map_pow] using h)
    have dj : m∣j := ⟨v,hv⟩
    exact ⟨(Nat.dvd_add_iff_left dj).mpr ⟨u,hu⟩,dj⟩

#print axioms lagarias_power_criterion
#print axioms lagarias_field_degree
end
end Arxiv.«2211.10788».HosoyaEvenRadicals
