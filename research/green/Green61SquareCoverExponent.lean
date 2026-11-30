import Green61DivisorPowerEnvelope
import Green61SquareBasisMoment

/-! # The Erdős–Newman lower exponent for the first n squares -/

open Finset Filter Green61DivisorPowerEnvelope Green61SquareBasisMoment
open scoped Pointwise

namespace Green61SquareCoverExponent

def threshold (r : ℕ) := 2^r * constant r

theorem maximum_power (n r : ℕ) (np : 0 < n) (rp : 0 < r) :
    (1+divisorMax n)^r ≤ threshold r*n^2 := by
  have h1 : 1 ≤ n^2 := Nat.pow_pos np
  obtain ⟨d,hd,eq⟩ := Finset.exists_mem_eq_sup (Icc 1 (n^2)) ⟨1,mem_Icc.mpr ⟨le_rfl,h1⟩⟩
    (fun d : ℕ => d.divisors.card)
  have dp : 0 < d := (mem_Icc.mp hd).1
  have pos : 0 < d.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr dp.ne'⟩
  change (1+(Icc 1 (n^2)).sup (fun d : ℕ => d.divisors.card))^r ≤ _
  rw [eq]
  calc
    _ ≤ (2*d.divisors.card)^r := Nat.pow_le_pow_left (by omega) _
    _ = 2^r*d.divisors.card^r := Nat.mul_pow ..
    _ ≤ 2^r*(constant r*d) := Nat.mul_le_mul_left _ (power r d rp dp)
    _ ≤ threshold r*n^2 := by
      rw [threshold,←Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (mem_Icc.mp hd).2

theorem integer_exponent (j n : ℕ) (np : 0 < n) (big : threshold (j+2) ≤ n)
    (A : Finset ℕ) (cover : (Icc 1 n).image (·^2) ⊆ A+A) :
    n^(2*j+1) ≤ A.card^(3*(j+2)) := by
  have h := Nat.pow_le_pow_left (cubic n A cover) (j+2)
  rw [Nat.mul_pow,←pow_mul,←pow_mul] at h
  have mul : n^(2*j+1)*n^3 ≤ A.card^(3*(j+2))*n^3 := by
    calc
      n^(2*j+1)*n^3 = n^(2*(j+2)) := by rw [←pow_add]; congr 1
      _ ≤ _ := h
      _ ≤ A.card^(3*(j+2))*(threshold (j+2)*n^2) :=
        Nat.mul_le_mul_left _ (maximum_power n (j+2) np (by omega))
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        calc
          threshold (j+2)*n^2 ≤ n*n^2 := Nat.mul_le_mul_right _ big
          _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right mul (Nat.pow_pos np)

theorem erdos_newman (ε : ℝ) (eps : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    (Icc 1 n).image (·^2) ⊆ A+A → (n : ℝ)^((2:ℝ)/3-ε) ≤ A.card := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop (max 1 (threshold (j+2)))] with n hn
  intro A cover
  have np : 0 < n := (le_max_left _ _).trans hn
  have h := integer_exponent j n np ((le_max_right _ _).trans hn) A cover
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have jp : 0 < (3*(j+2) : ℝ) := by positivity
  have jb := (div_lt_iff₀ eps).mp hj
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by positivity) jp).mp
  rw [←Real.rpow_mul (by positivity : 0 ≤ (n:ℝ))]
  calc
    _ ≤ (n:ℝ)^((2*j+1:ℕ):ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le nr
      push_cast
      nlinarith
    _ = (n:ℝ)^(2*j+1) := Real.rpow_natCast ..
    _ ≤ (A.card:ℝ)^(3*(j+2):ℕ) := by exact_mod_cast h
    _ = _ := by norm_cast

#print axioms maximum_power
#print axioms integer_exponent
#print axioms erdos_newman

end Green61SquareCoverExponent
