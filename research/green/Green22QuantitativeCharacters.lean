import Green22CommonTime

/-! # Effective approximation of a multiplicative phase on an initial interval -/

open Green22IntegerLogSpacing Green22DirichletMeanSquare Green22DivisorOverlap
open Green22DirichletShifts Green22CommonTime

namespace Green22QuantitativeCharacters

def exponent (M : ℕ) := 32768*M^2

def radius (M : ℕ) := M.factorial ^ (exponent M + 1)

noncomputable def height (M : ℕ) : ℝ := 65536 * (M+1 : ℝ) * (radius M : ℝ)^2

theorem numerical_gap {m d s R T : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hs : 0 < s) (hds : d ≤ s) (hsr : s ≤ R)
    (hsmall : 32768*m*d ≤ s) (hT : 65536*(m+1)*R^2 ≤ T) :
    m*(4*T*d+8*R*d^2) < (1/32:ℝ)^2 * (T*s-2*R*s^2) := by
  have hr := hs.trans_le hsr
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hd2 : d^2 ≤ R*s := by
    rw [sq]
    exact mul_le_mul (hds.trans hsr) hds hd hr.le
  have h1 := mul_le_mul_of_nonneg_right hsmall ht.le
  have h2 := mul_le_mul_of_nonneg_left hd2 (mul_nonneg hm hr.le)
  have h3 := mul_le_mul_of_nonneg_right hT hs.le
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsr hs.le) hr.le
  nlinarith only [h1,h2,h3,h4,mul_nonneg hm (mul_nonneg (sq_nonneg R) hs.le),
    mul_pos ht hs, mul_nonneg (sq_nonneg R) hs.le]

theorem exists_multiplier_time (M : ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, 0 < n → ‖c n‖ = 1)
    (hm : ∀ a b, 0 < a → 0 < b → c (a*b) = c a * c b) :
    ∃ t ∈ Set.Icc 0 (height M), ∀ y, 0 < y → y ≤ M → ‖multiplier c y t - 1‖ < 1/32 := by
  let Y := Finset.Icc 1 M
  let S := (radius M).divisors
  let U := (M.factorial ^ exponent M).divisors
  have hR : 0 < radius M := pow_pos (Nat.factorial_pos _) _
  have hs : ∀ n ∈ S, 0 < n ∧ n ≤ radius M := fun n hn =>
    ⟨Nat.pos_of_mem_divisors hn, Nat.le_of_dvd hR (Nat.dvd_of_mem_divisors hn)⟩
  have hu : U ⊆ S := by
    intro n hn
    exact Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors hn).trans
      (by unfold radius; rw [pow_succ]; exact dvd_mul_right _ _), hR.ne'⟩
  have hpos : (0:ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.2 ⟨1, Nat.mem_divisors.2 ⟨one_dvd _, hR.ne'⟩⟩
  have hT : 0 < height M := by unfold height; positivity
  have hur : (U.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hu
  have hsr : (S.card : ℝ) ≤ radius M := by exact_mod_cast Nat.card_divisors_le_self (radius M)
  let d : ℝ := S.card - U.card
  have hd : 0 ≤ d := sub_nonneg.mpr hur
  have hds : d ≤ (S.card : ℝ) := sub_le_self _ (Nat.cast_nonneg _)
  have hsmall : 32768*(M:ℝ)*d ≤ S.card := by
    have h := factorial_boundary M (exponent M)
    change d ≤ _ * (S.card:ℝ) at h
    have hj : 0 < (exponent M : ℝ)+1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hj] at h
    have he : (exponent M : ℝ) = 32768*(M:ℝ)^2 := by simp [exponent]
    rw [he] at h
    by_cases hM : M = 0
    · simp [hM]
    · have hM' : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
      apply (mul_le_mul_iff_of_pos_left hM').mp
      nlinarith only [h,hd]
  have hsum (y : ℕ) (hy : y ∈ Y) : (∫ t in (0:ℝ)..height M, cost S c y t) ≤
      4*height M*d + 8*radius M*d^2 := by
    have hy' := Finset.mem_Icc.1 hy
    exact integral_cost hu hy'.1 (scale_inner_subset (Nat.factorial_pos _) hy'.1
      (Nat.dvd_factorial hy'.1 hy'.2) _) hs c hc (fun n hn => hm y n hy'.1 (hs n (hu hn)).1) hT.le
  have hY : Y.card = M := by simp [Y]
  have hsum' := Finset.sum_le_sum hsum
  simp only [Finset.sum_const, nsmul_eq_mul, hY] at hsum'
  have henergy := (abs_le.mp (energy_error S c hs (fun n hn => hc n (hs n hn).1) (height M))).1
  have hlow : height M * S.card - 2*radius M*(S.card:ℝ)^2 ≤
      ∫ t in (0:ℝ)..height M, energy S c t := by unfold energy; linarith
  have hn := numerical_gap (Nat.cast_nonneg M) hd hpos hds hsr hsmall (T := height M) (le_refl _)
  obtain ⟨t,ht,hgood⟩ := common_time hT.le Y S c (by norm_num : (0:ℝ) ≤ 1/32)
    (hsum'.trans_lt (hn.trans_le (mul_le_mul_of_nonneg_left hlow (sq_nonneg _))))
  exact ⟨t,ht,fun y hy hyM => hgood y (Finset.mem_Icc.2 ⟨hy,hyM⟩)⟩

#print axioms exists_multiplier_time
end Green22QuantitativeCharacters
