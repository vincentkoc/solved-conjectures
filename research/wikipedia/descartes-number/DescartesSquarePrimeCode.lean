import DescartesSpoofDivisorCode

/-! The divisor certificate for a prime occurring exactly once in the square root. -/

set_option pp.fullNames true

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace DescartesNumber.SpoofDensity

theorem square_prime_code {p u : ℕ} (hp : p.Prime) (up : 0<u) (free : ¬p∣u)
    (passes : Passes ((u*p)^2)) :
    p∣σ 1 (u^2) ∨
      (deficit ((u*p)^2) ∣ 2*u^2 ∧
        (2*u^2-σ 1 (u^2))*p^2=σ 1 (u^2)*(p+1)+deficit ((u*p)^2) ∧
        0<2*u^2-σ 1 (u^2)) := by
  obtain ⟨w,_,hw⟩ := passes
  have mp : 0<(u*p)^2 := pow_pos (mul_pos up hp.pos) 2
  obtain ⟨dp,_,eq⟩ := deficit_data mp hw
  have co := (hp.coprime_iff_not_dvd.mpr free).symm
  have sig : σ 1 ((u*p)^2)=σ 1 (u^2)*(p^2+p+1) := by
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((co.pow_left 2).pow_right 2),
      sigma_one_apply_prime_pow hp]
    congr 1
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceAdd,pow_zero,pow_one]
    ring
  have h : deficit ((u*p)^2)+σ 1 ((u*p)^2)=2*(u*p)^2 :=
    Nat.sub_add_cancel (by unfold deficit at dp; omega)
  rw [sig] at h
  by_cases pt : p∣σ 1 (u^2)
  · exact Or.inl pt
  right
  have pm : p ∣ 2*(u*p)^2 := ⟨2*u^2*p,by ring⟩
  have pd : ¬p ∣ deficit ((u*p)^2) := by
    intro bad
    rw [← h] at pm
    have dv := (hp.dvd_mul.mp ((Nat.dvd_add_right bad).mp pm)).resolve_left pt
    have pre : p ∣ p^2+p := ⟨p+1,by ring⟩
    exact hp.not_dvd_one ((Nat.dvd_add_right pre).mp dv)
  have dd : deficit ((u*p)^2) ∣ (2*u^2)*p^2 := ⟨w+1,by rw [eq];ring⟩
  have du := ((hp.coprime_iff_not_dvd.mpr pd).symm.pow_right 2).dvd_of_dvd_mul_right dd
  have gap : σ 1 (u^2)<2*u^2 := by
    by_contra! no
    have le := Nat.mul_le_mul_right (p^2) no
    nlinarith only [h,dp,le,Nat.zero_le (σ 1 (u^2)*p),Nat.zero_le (σ 1 (u^2))]
  have sub := congrArg (·*p^2) (Nat.sub_add_cancel gap.le)
  exact ⟨du,by nlinarith only [sub,h],Nat.sub_pos_of_lt gap⟩

theorem quadratic_code_injective {a t d p q : ℕ} (dp : 0<d)
    (ep : a*p^2=t*(p+1)+d) (eq : a*q^2=t*(q+1)+d) : p=q := by
  have above (z : ℕ) (e : a*z^2=t*(z+1)+d) : t<a*z := by
    by_contra! h
    have le := Nat.mul_le_mul_right z h
    nlinarith only [e,le,dp,Nat.zero_le t]
  have root (i j : ℕ) (ij : i<j) (ei : a*i^2=t*(i+1)+d) (ej : a*j^2=t*(j+1)+d) : False := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt ij
    rw [hk] at ej
    have p := above i ei
    have c := Nat.mul_lt_mul_of_pos_right p (Nat.succ_pos k)
    nlinarith only [ei,ej,c,Nat.zero_le (a*(k+1)^2),Nat.zero_le (a*i*(k+1))]
  exact le_antisymm (le_of_not_gt fun h => root q p h eq ep) (le_of_not_gt fun h => root p q h ep eq)

#print axioms DescartesNumber.SpoofDensity.square_prime_code
#print axioms DescartesNumber.SpoofDensity.quadratic_code_injective
end DescartesNumber.SpoofDensity
