import CunninghamJonesShiftedDivisorSums
import Mathlib.NumberTheory.Divisors

/-! The divisor-count factor in the cyclotomic index bound is small for almost every degree. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

def manyDegreeDivisors (D X : ℕ) := (Icc 1 X).filter fun j => D≤j.divisors.card

theorem degree_divisor_sum (X : ℕ) : ∑ j∈Icc 1 X,j.divisors.card=∑ d∈Icc 1 X,(positiveMultiples X d).card := by
  let I := Icc 1 X
  have eq (j : ℕ) (hj : j∈I) : j.divisors=I.filter (·∣j) := by
    ext d
    obtain ⟨jp,jx⟩ := mem_Icc.mp hj
    simp only [Nat.mem_divisors,mem_filter,mem_Icc,I]
    constructor
    · rintro ⟨dvd,_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos dvd jp,(Nat.le_of_dvd jp dvd).trans jx⟩,dvd⟩
    · rintro ⟨_,dvd⟩
      exact ⟨dvd,by omega⟩
  have rev (d : ℕ) : I.filter (d∣·)=positiveMultiples X d := by
    ext j
    simp only [positiveMultiples,I,mem_Icc,mem_range,mem_filter]
    omega
  calc
    _ = ∑ j∈I,(I.filter (·∣j)).card := sum_congr rfl (fun j hj => congrArg card (eq j hj))
    _ = ∑ j∈I,∑ d∈I,if d∣j then 1 else 0 := by simp only [card_filter]
    _ = ∑ d∈I,∑ j∈I,if d∣j then 1 else 0 := sum_comm
    _ = _ := by simp only [←card_filter,rev,I]

theorem many_divisors_count (D X : ℕ) :
    (D:ℝ)*(manyDegreeDivisors D X).card≤(X:ℝ)*(1+Real.log X) := by
  let S := manyDegreeDivisors D X
  have cost : D*S.card≤∑ j∈Icc 1 X,j.divisors.card := by
    have mark := sum_le_sum (s:=S) (f:=fun _ => D) (g:=fun j => j.divisors.card) (fun j hj => (mem_filter.mp hj).2)
    rw [sum_const,nsmul_eq_mul,mul_comm] at mark
    exact mark.trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [degree_divisor_sum] at cost
  have h := (Nat.cast_le.mpr cost : (↑(D*S.card):ℝ)≤_)
  push_cast at h
  have term (d : ℕ) (hd : d∈Icc 1 X) : ((positiveMultiples X d).card:ℝ)≤(X:ℝ)*(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (mem_Icc.mp hd).1 : 0<(d:ℝ))]
    exact positive_multiples_bound d X
  have s := sum_le_sum term
  rw [←mul_sum] at s
  exact (h.trans s).trans (mul_le_mul_of_nonneg_left (reciprocal_sum_bound X) (Nat.cast_nonneg _))

#print axioms degree_divisor_sum
#print axioms many_divisors_count
end
end CunninghamChain.JonesFactorCounting
