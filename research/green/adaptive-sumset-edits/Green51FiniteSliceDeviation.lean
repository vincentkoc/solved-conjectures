import Green51FiniteSliceEnvelope
import Green51SubsetExponentialBound

/-! # A two-sided tail for an integer statistic extended from typical samples -/

open scoped Pointwise

open Finset Real Green51UniformSliceConcentration
namespace Green51RootedSumsetInfluence
open scoped Classical
variable {ι : Type*} [DecidableEq ι]

noncomputable def extended_mean (E : Finset ι) (s : ℕ) (w : Finset ι→ℝ) :=
  (∑ A∈E.powersetCard s,w A)/(E.powersetCard s).card

noncomputable def extended_failures (E : Finset ι) (s : ℕ) (w : Finset ι→ℝ) (τ : ℝ) :=
  (E.powersetCard s).filter fun A => τ≤|w A-extended_mean E s w|

theorem extended_tail (E : Finset ι) (s : ℕ) (room : s≤E.card) (w : Finset ι→ℝ) {L t τ : ℝ}
    (lp : 0≤L) (dif : swap_bound E s w L) (tp : 0≤t) (sm : t*L≤1) :
    ((extended_failures E s w τ).card:ℝ)/(E.powersetCard s).card ≤ 2*exp (s*(t*L)^2-t*τ) := by
  let S := E.powersetCard s
  let B := extended_failures E s w τ
  let f (A : Finset ι) := w A-extended_mean E s w
  have mg (u : ℝ) (small : |u| * L≤1) :
      (∑ A∈S,exp (u*f A))/S.card≤exp (s*(u*L)^2) :=
    centered_exponential E s w lp small room dif
  have up := mg t (by simpa [abs_of_nonneg tp] using sm)
  have down := mg (-t) (by simpa [abs_of_nonneg tp] using sm)
  have pt (A : Finset ι) (bad : A∈B) : exp (t*τ)≤exp (t*f A)+exp (-t*f A) := by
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
  change (B.card:ℝ)/S.card≤2*exp (s*(t*L)^2-t*τ)
  rw [exp_sub,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [frac,up,down]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.extended_mean
#print axioms Green51RootedSumsetInfluence.extended_failures
#print axioms Green51RootedSumsetInfluence.extended_tail
