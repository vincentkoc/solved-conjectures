import Green26CoordinateRestrictionMass
import Green26KernelCoordinates

/-! # Ternary cube mass on a coordinate chart -/

open Finset Green26TernaryDifferenceWeights
open scoped Classical

namespace Green26TernaryChartMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem digit_le (v : F) : digit v ≤ 2 := by
  by_cases h : v = 0 <;> simp [digit,h]

theorem split (J : Finset ι) (v : ι → F) :
    weight v = weight (fun i : J => v i) * ∏ i ∈ Jᶜ, digit (v i) := by
  classical
  unfold weight
  rw [← Finset.prod_mul_prod_compl J (fun i => digit (v i))]
  congr 1
  exact Finset.prod_coe_sort J (fun i => digit (v i)) |>.symm

theorem max_mass (J : Finset ι) (f : (J → F) → ι → F) (hf : ∀ z (i : J), f z i = z i) :
    (∑ z, weight (f z)) ≤ 4^#J * 2^#Jᶜ := by
  classical
  calc
    _ ≤ ∑ z : J → F, weight z * 2^#Jᶜ := by
      apply sum_le_sum
      intro z _
      rw [split J,show (fun i : J => f z i.val) = z from funext (hf z)]
      exact Nat.mul_le_mul_left _ (prod_le_pow_card _ _ _ (fun i _ => digit_le _))
    _ = _ := by
      rw [← sum_mul]
      congr 1
      convert! total (ι := J)
      simp

/-- A dependent coordinate which is nonzero on a half-mass set costs at
least a quarter of the largest possible chart mass. -/
theorem loss (J : Finset ι) (f : (J → F) → ι → F) (hf : ∀ z (i : J), f z i = z i)
    (j : ι) (hj : j ∉ J)
    (hzero : 2 * (∑ z, if f z j = 0 then weight z else 0) ≤ 4^#J) :
    4 * (∑ z, weight (f z)) ≤ 3 * (4^#J * 2^#Jᶜ) := by
  classical
  have hj' : j ∈ Jᶜ := mem_compl.mpr hj
  have hpow : 2 ^ #Jᶜ = 2 * 2 ^ #(Jᶜ.erase j) := by
    rw [← Finset.card_erase_add_one hj',pow_succ,mul_comm]
  have point (z : J → F) :
      2 * weight (f z) ≤ 2^#Jᶜ * (weight z + if f z j = 0 then weight z else 0) := by
    rw [split J,show (fun i : J => f z i.val) = z from funext (hf z)]
    rw [← mul_prod_erase _ _ hj',hpow]
    have h := prod_le_pow_card (Jᶜ.erase j) (fun i => digit (f z i)) 2 (fun i _ => digit_le _)
    have hh := Nat.mul_le_mul_left (weight z) h
    simp only [digit] at hh
    by_cases hz : f z j = 0 <;> simp [digit,hz] <;> nlinarith
  have hsum := sum_le_sum (s := univ) (fun z _ => point z)
  simp only [← mul_sum, sum_add_distrib] at hsum
  have htotal : (∑ z : J → F, weight z) = 4^#J := by
    convert! total (ι := J)
    simp
  rw [htotal] at hsum
  nlinarith [Nat.mul_le_mul_left (2 ^ #Jᶜ) hzero]

end Green26TernaryChartMass

#print axioms Green26TernaryChartMass.split
#print axioms Green26TernaryChartMass.max_mass
#print axioms Green26TernaryChartMass.loss
