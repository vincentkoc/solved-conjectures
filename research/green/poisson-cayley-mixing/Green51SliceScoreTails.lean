import Green51SpatialScoreMeans

/-! # Exponential deviation for one spatial test and a bounded change of multiplicity weights -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51PopularLayers Green51UniformSliceConcentration
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def score_bad {n : ℕ} (s : ℕ) (w : Cube n→ℝ) (v : ℕ→ℝ) (τ : ℝ) :=
  (Ω n s).filter fun A => τ≤|score w v A-score_mean s w v|

theorem score_tail {n s : ℕ} (room : s≤Fintype.card (Cube n)) (w : Cube n→ℝ) (v : ℕ→ℝ)
    (ww : ∀ a, |w a|≤1) (vv : ∀ j,0≤v j ∧ v j≤1) {t τ : ℝ} (tp : 0≤t) (sm : t*(2*s)≤1) :
    ((score_bad s w v τ).card:ℝ)/(Ω n s).card≤2*exp (s*(t*(2*s))^2-t*τ) := by
  let S := Ω n s
  let B := score_bad s w v τ
  let f (A : Finset (Cube n)) := score w v A-score_mean s w v
  have mg (u : ℝ) (small : |u| *(2*s)≤1) :
      (∑ A∈S,exp (u*f A))/S.card≤exp (s*(u*(2*s))^2) :=
    centered_exponential univ s _ (by positivity) small (by simpa only [card_univ] using room) (exchange_score w v ww vv s)
  have up := mg t (by simpa [abs_of_nonneg tp] using sm)
  have down := mg (-t) (by simpa [abs_of_nonneg tp] using sm)
  have pt (A : Finset (Cube n)) (bad : A∈B) : exp (t*τ)≤exp (t*f A)+exp (-t*f A) := by
    have b : τ≤|f A| := (mem_filter.mp bad).2
    by_cases sign : 0≤f A
    · rw [abs_of_nonneg sign] at b
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left b tp)).trans (by linarith [exp_pos (-t*f A)])
    · rw [abs_of_neg (lt_of_not_ge sign)] at b
      have bound := exp_le_exp.mpr (mul_le_mul_of_nonneg_left b tp)
      rw [mul_neg,←neg_mul] at bound
      linarith only [bound,exp_pos (t*f A)]
  have total : (B.card:ℝ)*exp (t*τ)≤∑ A∈S,(exp (t*f A)+exp (-t*f A)) := by
    calc _ = ∑ _A∈B,exp (t*τ) := by simp
         _ ≤ _ := sum_le_sum pt
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have frac := div_le_div_of_nonneg_right total (show (0:ℝ)≤S.card by positivity)
  rw [sum_add_distrib,add_div,mul_div_right_comm] at frac
  simp only [neg_mul,even_two.neg_pow] at down frac
  change (B.card:ℝ)/S.card≤2*exp (s*(t*(2*s))^2-t*τ)
  rw [exp_sub,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [frac,up,down]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.score_bad
#print axioms Green51PoissonCayleyMixing.score_tail
