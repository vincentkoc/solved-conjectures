import Mathlib

/-! Relative heights of integral polynomial evaluations in a fixed number field. -/
namespace CunninghamChain.JonesUnitEquations
open Height Finset Polynomial Real
open scoped Polynomial
variable {K : Type} [Field K] [NumberField K]

theorem height_int_le (z : ℤ) {k : ℕ} (bound : z.natAbs ≤ 2^k) :
    logHeight₁ (z:K) ≤ (totalWeight K : ℝ)*k*log 2 := by
  have upper (n : ℕ) (h : n ≤ 2^k) :
      logHeight₁ (n:K) ≤ (totalWeight K : ℝ)*k*log 2 := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp;positivity
    have sum:=logHeight₁_sum_le (range n) (fun _=>(1:K))
    simp at sum
    have lg:=Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast hn)
      (show (n:ℝ)≤(2:ℝ)^k by exact_mod_cast h)
    rw [Real.log_pow] at lg
    calc
      _ ≤ _ := sum
      _ ≤ (totalWeight K : ℝ)*((k:ℝ)*log 2) := by gcongr
      _ = _ := by ring
  rcases z with n|n
  · simpa using upper n bound
  · simpa only [Int.cast_negSucc,←Nat.cast_succ, logHeight₁_neg] using upper (n+1) bound

theorem height_eval_le {A : ℤ[X]} {j k : ℕ} (d : A.natDegree<j)
    (coeff : ∀ i,(A.coeff i).natAbs≤2^k) {x : K} {H : ℝ} (hx : logHeight₁ x≤H) (hH : 0≤H) :
    logHeight₁ (aeval x A) ≤ totalWeight K*log j+
      j*((totalWeight K : ℝ)*k*log 2+j*H) := by
  rw [aeval_eq_sum_range' d]
  apply (logHeight₁_sum_le ..).trans
  simp only [card_range]
  simp only [zsmul_eq_mul]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i∈range j,((totalWeight K : ℝ)*k*log 2+j*H) := by
      apply sum_le_sum
      intro i hi
      apply (logHeight₁_mul_le ..).trans
      rw [logHeight₁_pow]
      exact add_le_add (height_int_le _ (coeff i))
        ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) hH))
    _ = _ := by simp; ring

#print axioms height_eval_le
end CunninghamChain.JonesUnitEquations
