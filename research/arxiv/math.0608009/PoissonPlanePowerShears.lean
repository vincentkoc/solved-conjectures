import PoissonPlaneTopCoefficient

/-! Degrees in the first variable and power shears for a plane Jacobian pair. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

theorem degree_relation (F G : K[X][X]) (h : jacobian F G = 1)
    (hd : 0 < F.natDegree) (hj : 0 < G.natDegree) :
    F.natDegree * G.leadingCoeff.natDegree = G.natDegree * F.leadingCoeff.natDegree := by
  obtain ⟨D,hD⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨J,hJ⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have f : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)
  have g : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hj)
  obtain ⟨c,eq⟩ := leading_powers f (Nat.succ_pos D) (Nat.succ_pos J)
    (leading_relation F G h hD hJ)
  have cn : c ≠ 0 := by
    rintro rfl
    rw [map_zero,zero_mul] at eq
    exact pow_ne_zero _ g eq
  simpa only [hD,hJ,natDegree_pow,natDegree_C_mul cn] using congrArg natDegree eq

theorem leading_shear {a b : K[X]} (ha : a ≠ 0) {d k : ℕ} (hd : 0 < d)
    (rel : ((d*k:ℕ):K[X])*a.derivative*b = (d:K[X])*a*b.derivative) :
    ∃ c : K, b = C c * a^k := by
  apply wronskian_scalar (pow_ne_zero _ ha)
  have dh : (d:K[X]) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply (mul_eq_zero.mp (show (d:K[X])*a * wronskian b (a^k) = 0 from ?_)).resolve_left
    (mul_ne_zero dh ha)
  rcases k with _ | k
  · simpa [wronskian] using rel.symm
  · rw [wronskian,derivative_pow]
    simp only [Nat.succ_sub_one, pow_succ, map_natCast]
    push_cast at rel ⊢
    linear_combination a^(k+1) * rel

#print axioms Arxiv.«math.0608009».LeadingCoordinates.degree_relation
#print axioms Arxiv.«math.0608009».LeadingCoordinates.leading_shear

end Arxiv.«math.0608009».LeadingCoordinates
