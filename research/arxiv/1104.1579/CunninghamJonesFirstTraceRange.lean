import CunninghamJonesTraceEnergy
import CunninghamJonesFactorDegreeCeiling

/-! A nonexceptional constant-two factor forces a wrap in the trace congruence. -/
namespace CunninghamChain
open Polynomial
open scoped Polynomial

theorem jones_unwrapped_factor_degree {t j k : ℕ} (ht : 9≤t) (ho : Odd t)
    (len : j+1=(t+1)*k) (unwrapped : 3*k<jonesConstant t-1)
    {A : ℤ[X]} (ha : A.Monic) (hd : 0<A.natDegree) (dv : A∣jonesSumPolynomial (jonesConstant t) j)
    (c : A.coeff 0=2) : j=t := by
  by_contra ne
  have hk : 2≤k := by rcases k with _|(_|k) <;> simp_all
  have hm : 2≤jonesConstant t := by omega
  have mod := jones_factor_trace_congruence ho hm len ha hd dv c
  have tr := jones_factor_trace_energy hm ha dv
  rw [c] at tr
  have lo := neg_le_abs A.nextCoeff
  have hi := le_abs_self A.nextCoeff
  have pos : 0≤(A.natDegree:ℤ)+A.nextCoeff := by
    by_cases lin : A.natDegree=1
    · have eq : A.nextCoeff=2 := by rw [nextCoeff_of_natDegree_pos hd,lin];exact c
      omega
    · omega
  have forced : (3:ℤ)*k≤(A.natDegree:ℤ)+A.nextCoeff := by
    by_contra! small
    have h := Int.le_of_dvd (by omega : 0<3*(k:ℤ)-((A.natDegree:ℤ)+A.nextCoeff)) (Int.modEq_iff_dvd.mp mod)
    omega
  have floor : 2*k≤A.natDegree+1 := by omega
  have ceiling := jones_factor_degree_ceiling (by omega) ho ha dv c
  rw [len] at ceiling
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
  have sub : 9+u-2=7+u := by omega
  rw [sub] at ceiling
  nlinarith only [Nat.mul_le_mul_left (7+u) floor,ceiling]

theorem jones_prime_power_first_trace_range {t j : ℕ} (ht : 9≤t) (ho : Odd t)
    (hp : IsPrimePow ((2^t+1)/3)) (hj : 0<j)
    (bound : 3*(j+1)<(t+1)*(jonesConstant t-1)) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) ↔ j≠t := by
  constructor
  · intro h eq
    subst j
    exact ((jones_prime_power_part_range t t (by omega) ho hp hj (Or.inl (by nlinarith))).mp h) rfl
  · intro ne
    by_contra red
    obtain ⟨A,B,ha,_,prod,hd,c,_⟩ := jones_factor_two_of_prime_power hp hj red
    have dv : A∣jonesSumPolynomial (jonesConstant t) j := ⟨B,prod.symm⟩
    have cls := jones_constant_two_degree_class (by omega) ho hj ha dv c
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by simp : t.Coprime (t+1))).mpr cls
    obtain ⟨k,len⟩ := Nat.modEq_zero_iff_dvd.mp (h.2.add_right 1 |>.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    have cut : 3*k<jonesConstant t-1 := by
      rw [len,show 3*((t+1)*k)=(t+1)*(3*k) by ring] at bound
      exact Nat.lt_of_mul_lt_mul_left bound
    exact ne (jones_unwrapped_factor_degree ht ho len cut ha hd dv c)

#print axioms jones_unwrapped_factor_degree
#print axioms jones_prime_power_first_trace_range
end CunninghamChain
