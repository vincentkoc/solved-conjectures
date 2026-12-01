import Mathlib

/-! The positive divisor certificate behind Tóth's set of potential spoof factors. -/

set_option pp.fullNames true

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
namespace DescartesNumber.SpoofDensity

/-- The arithmetic equation allows every positive pseudo-prime parameter, including even ones. -/
def Passes (m : ℕ) : Prop := ∃ w : ℕ, 0 < w ∧ σ 1 m*(w+1)=2*m*w

def deficit (m : ℕ) := 2*m-σ 1 m

theorem deficit_data {m w : ℕ} (mp : 0 < m) (eq : σ 1 m*(w+1)=2*m*w) :
    0 < deficit m ∧ deficit m*w=σ 1 m ∧ deficit m*(w+1)=2*m := by
  have sp := sigma_pos 1 m mp.ne'
  have lt : σ 1 m < 2*m := by
    by_contra! ge
    nlinarith only [mul_le_mul_of_nonneg_right ge (Nat.zero_le w),eq,sp]
  have d := Nat.sub_add_cancel lt.le
  change deficit m+σ 1 m=2*m at d
  have pos : 0<deficit m := Nat.sub_pos_of_lt lt
  have prod := congrArg (·*w) d
  exact ⟨pos,by nlinarith only [prod,eq],by nlinarith only [prod,eq,d]⟩

/-- At an exactly-once prime, either it divides the smaller sigma value or the deficit
divides twice the cofactor and determines the prime. -/
theorem large_prime_code {p u : ℕ} (hp : p.Prime) (up : 0 < u) (free : ¬p ∣ u)
    (passes : Passes (u*p)) :
    p ∣ σ 1 u ∨ (deficit (u*p) ∣ 2*u ∧
      deficit (u*p)+σ 1 u = (2*u-σ 1 u)*p ∧ 0 < 2*u-σ 1 u) := by
  obtain ⟨w,_,h⟩ := passes
  have data := deficit_data (mul_pos up hp.pos) h
  have sig : σ 1 (u*p) = σ 1 u*(p+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr free).symm]
    have val := sigma_one_apply_prime_pow (i:=1) hp
    simp [Finset.sum_range_succ,add_comm] at val
    rw [val]
  have sum : deficit (u*p)+σ 1 (u*p)=2*(u*p) :=
    Nat.sub_add_cancel (by have := data.1; unfold deficit at this; omega)
  rw [sig] at sum
  by_cases ps : p ∣ σ 1 u
  · exact Or.inl ps
  right
  have nd : ¬p ∣ deficit (u*p) := by
    intro hd
    have dvd : p ∣ deficit (u*p)+σ 1 u*(p+1) := sum ▸ dvd_mul_of_dvd_right (dvd_mul_left p u) 2
    have q := (Nat.dvd_add_right hd).mp dvd
    exact ps ((hp.dvd_mul.mp q).resolve_right (by
      intro hh
      have one : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hh
      exact hp.not_dvd_one one))
  have dp := hp.coprime_iff_not_dvd.mpr nd
  have all : deficit (u*p) ∣ (2*u)*p := ⟨w+1,by rw [data.2.2]; ring⟩
  have du : deficit (u*p) ∣ 2*u := dp.symm.dvd_of_dvd_mul_right all
  have gap : σ 1 u < 2*u := by
    by_contra! no
    nlinarith only [sum,data.1,mul_le_mul_of_nonneg_right no (Nat.zero_le p),Nat.zero_le (σ 1 u)]
  have sub := Nat.sub_add_cancel gap.le
  exact ⟨du,by nlinarith only [sum,congrArg (·*p) sub],Nat.sub_pos_of_lt gap⟩

#print axioms DescartesNumber.SpoofDensity.deficit_data
#print axioms DescartesNumber.SpoofDensity.large_prime_code
end DescartesNumber.SpoofDensity
