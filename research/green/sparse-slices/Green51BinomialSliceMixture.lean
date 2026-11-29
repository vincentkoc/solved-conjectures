import Green51MissingPairRatios
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-! # Thinning a fixed-size row by binomial weights -/

open scoped Pointwise

namespace Green51SliceThreshold
open Finset
def mass (m j : ℕ) (p : ℝ) : ℝ := p^j * (1-p)^(m-j) * m.choose j

theorem mass_nonneg (m j : ℕ) {p : ℝ} (p₀ : 0≤p) (p₁ : p≤1) : 0≤mass m j p := by
  unfold mass
  positivity

theorem total_mass (m : ℕ) (p : ℝ) : ∑ j∈range (m+1), mass m j p = 1 := by
  unfold mass
  rw [←add_pow,show p+(1-p)=1 by ring,one_pow]

theorem first_mass (m : ℕ) (p : ℝ) : ∑ j∈range (m+1), (j:ℝ)*mass m j p = (m:ℝ)*p := by
  cases m with
  | zero => simp [mass]
  | succ m =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero]
    calc
      _ = ∑ j∈range (m+1), (m+1:ℝ)*p*mass m j p := by
        apply sum_congr rfl
        intro j _
        have choose : ((m+1).choose (j+1):ℝ)*(j+1)=(m+1:ℝ)*m.choose j := by
          exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
        simp only [mass,Nat.succ_sub_succ_eq_sub,Nat.cast_succ,pow_succ]
        linear_combination (p^j*p*(1-p)^(m-j))*choose
      _ = _ := by rw [←mul_sum,total_mass,mul_one,Nat.cast_succ]

theorem decreasing_mix (m k : ℕ) (hk : 0<k) (f : ℕ → ℝ)
    (nn : ∀ j, 0≤f j) (anti : ∀ j≤k, f k≤f j) {p : ℝ} (p₀ : 0≤p) (p₁ : p≤1) :
    (1-(m:ℝ)*p/k)*f k ≤ ∑ j∈range (m+1), mass m j p * f j := by
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have step (j : ℕ) : mass m j p * f k ≤
      mass m j p * f j + (j*mass m j p)*(f k/k) := by
    by_cases small : j≤k
    · exact (mul_le_mul_of_nonneg_left (anti j small) (mass_nonneg m j p₀ p₁)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg m j p₀ p₁))
          (div_nonneg (nn k) kp.le)))
    · have hkj : (k:ℝ)≤j := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge small))
      have inc := mul_le_mul_of_nonneg_right hkj (div_nonneg (nn k) kp.le)
      have eq : (k:ℝ)*(f k/k)=f k := by field_simp
      rw [eq] at inc
      have mul := mul_le_mul_of_nonneg_left inc (mass_nonneg m j p₀ p₁)
      nlinarith only [mul,mul_nonneg (mass_nonneg m j p₀ p₁) (nn j)]
  have h := sum_le_sum (s:=range (m+1)) (fun j _ => step j)
  rw [←sum_mul,total_mass,one_mul,sum_add_distrib,←sum_mul,first_mass] at h
  calc
    _ = f k-(m:ℝ)*p*(f k/k) := by ring
    _ ≤ _ := by linarith only [h]

end Green51SliceThreshold

#print axioms Green51SliceThreshold.mass
#print axioms Green51SliceThreshold.mass_nonneg
#print axioms Green51SliceThreshold.total_mass
#print axioms Green51SliceThreshold.first_mass
#print axioms Green51SliceThreshold.decreasing_mix
