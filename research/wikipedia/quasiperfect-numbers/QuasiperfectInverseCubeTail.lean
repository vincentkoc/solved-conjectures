import FormalConjectures.Wikipedia.QuasiperfectNumbers

/-! # A finite inverse-cube tail for the cofactor estimate -/

open Finset

namespace QuasiperfectNumbers.DivisorSpacing

/-- A uniform finite tail estimate, including empty intervals. -/
theorem inverse_cube_tail {D H : ℕ} (hD : 0 < D) :
    ∑ e ∈ Finset.Icc D H, 1 / (e : ℝ)^3 ≤ 2/(D : ℝ)^2 := by
  by_cases h : D ≤ H
  · have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have ht : ∑ e ∈ Finset.Icc D H, 1 / (e : ℝ)^3 ≤
        ∑ e ∈ Finset.Icc D H, (2/(D:ℝ)) * (1/(e:ℝ) - 1/((e:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro e he
      have hle : (D : ℝ) ≤ e := by exact_mod_cast (Finset.mem_Icc.mp he).1
      have he' := lt_of_lt_of_le hD' hle
      have hone : (1:ℝ) ≤ e := by exact_mod_cast hD.trans_le (Finset.mem_Icc.mp he).1
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ (e:ℝ)+1 by positivity),
        mul_nonneg he'.le (sub_nonneg.mpr hone)]
    rw [← Finset.mul_sum] at ht
    have tel (j : ℕ) : ∑ e ∈ Finset.Icc D (D+j), (1/(e:ℝ)-1/((e:ℝ)+1)) =
        1/(D:ℝ)-1/((D+j:ℕ)+1:ℝ) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.add_succ, Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [tel] at ht
    apply ht.trans
    calc
      _ ≤ (2/(D:ℝ))*(1/(D:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sub_le_self _ (by positivity)
      _ = _ := by ring
  · simp [Finset.Icc_eq_empty_of_lt (lt_of_not_ge h)]; positivity

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.inverse_cube_tail
