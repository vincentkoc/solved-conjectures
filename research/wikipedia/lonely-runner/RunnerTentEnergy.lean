import RunnerFourierBox

/-! Size and first differences of alternating tent coefficients for an antipodal Fourier kernel. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

def tent (M : ℕ) (j : ℤ) : ℤ := max 0 ((M:ℤ)-|j-(M:ℤ)|)

theorem tent_nonneg (M : ℕ) (j : ℤ) : 0≤tent M j := le_max_left ..

theorem tent_step (M : ℕ) (j : ℤ) : |tent M j-tent M (j-1)|≤1 := by
  have ha := abs_sub_abs_le_abs_sub (j-(M:ℤ)) (j-1-(M:ℤ))
  have hb := abs_sub_abs_le_abs_sub (j-1-(M:ℤ)) (j-(M:ℤ))
  rw [show j-(M:ℤ)-(j-1-(M:ℤ))=1 by ring,abs_one] at ha
  rw [show j-1-(M:ℤ)-(j-(M:ℤ))= -1 by ring,abs_neg,abs_one] at hb
  unfold tent
  rw [abs_le]
  omega

noncomputable def alternatingTent (M : ℕ) (j : ℤ) : ℝ := (-1:ℝ)^j * (tent M j:ℝ)

theorem alternating_sq (M : ℕ) (j : ℤ) : alternatingTent M j^2=(tent M j:ℝ)^2 := by
  unfold alternatingTent
  rw [mul_pow,← zpow_natCast,← zpow_mul,zpow_mul']
  norm_num

theorem difference_sq (M : ℕ) (j : ℤ) :
    (alternatingTent M j+alternatingTent M (j-1))^2≤1 := by
  have he : (-1:ℝ)^(j-1)= -(-1:ℝ)^j := by rw [zpow_sub₀ (by norm_num),zpow_one]; ring
  have hz : |(-1:ℝ)^j|=1 := by rw [abs_zpow]; norm_num
  have h := tent_step M j
  have hh : |(tent M j:ℝ)-tent M (j-1)|≤1 := by exact_mod_cast h
  have hd : |alternatingTent M j+alternatingTent M (j-1)|≤1 := by
    unfold alternatingTent
    rw [he,show (-1:ℝ)^j*(tent M j:ℝ)+ -(-1:ℝ)^j*(tent M (j-1):ℝ)=
      (-1:ℝ)^j*((tent M j:ℝ)-tent M (j-1)) by ring,abs_mul,hz,one_mul]
    exact hh
  exact (sq_le_one_iff_abs_le_one _).mpr hd

def tentRange (M : ℕ) : Finset ℤ := Icc 0 (2*M)

theorem plateau_energy (M : ℕ) : (M:ℝ)^3 ≤
    8*∑ j∈tentRange M,alternatingTent M j^2 := by
  classical
  let L : Finset ℤ := Icc (((M+1)/2:ℕ):ℤ) M
  have hsub : L⊆tentRange M := by
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨(Nat.cast_nonneg _).trans hl,hu.trans (by omega)⟩
  have hmass : (M:ℝ) ≤ 2*L.card := by
    dsimp [L]
    rw [Int.card_Icc]
    exact_mod_cast (show M≤2*((M:ℤ)+1-((M+1)/2:ℕ)).toNat by omega)
  have hlower (j : ℤ) (hj : j∈L) : (M:ℝ)^2≤4*alternatingTent M j^2 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    have eh : tent M j=j := by unfold tent; rw [abs_of_nonpos (sub_nonpos.mpr hu)]; omega
    have hh : (M:ℝ)≤2*j := by exact_mod_cast (show (M:ℤ)≤2*j by omega)
    rw [alternating_sq,eh]
    nlinarith [sq_nonneg (2*(j:ℝ)-M),mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg M : (0:ℝ)≤M)]
  have hs := sum_le_sum hlower
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at hs
  have hs' := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (alternatingTent M i))
  nlinarith [mul_le_mul_of_nonneg_right hmass (sq_nonneg (M:ℝ))]

#print axioms LonelyRunnerConjecture.HalfScale.plateau_energy
#print axioms LonelyRunnerConjecture.HalfScale.difference_sq

end LonelyRunnerConjecture.HalfScale
