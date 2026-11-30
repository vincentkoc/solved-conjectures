import Green51SubsetExponentialBound

/-! # A two-sided exponential tail for a function on a uniform slice -/

open scoped Pointwise

open Finset Real Green51UniformSliceConcentration
namespace Green51CrossSumProfiles
open scoped Classical
variable {V : Type*} [DecidableEq V]

noncomputable def deviations (E : Finset V) (b : ℕ) (w : Finset V→ℝ) (m τ : ℝ) :=
  (E.powersetCard b).filter fun B => τ≤|w B-m|

theorem exchange_tail (E : Finset V) {b : ℕ} (room : b≤E.card) (w : Finset V→ℝ) {L t : ℝ}
    (pos : 0≤L) (dif : swap_bound E b w L) (tp : 0≤t) (small : t*L≤1) (τ : ℝ) :
    let S := E.powersetCard b
    let m := (∑ B∈S,w B)/S.card
    ((deviations E b w m τ).card:ℝ)/S.card≤2*exp (b*(t*L)^2-t*τ) := by
  classical
  dsimp only
  let S := E.powersetCard b
  let m := (∑ B∈S,w B)/S.card
  let f (B : Finset V) := w B-m
  let D := deviations E b w m τ
  have mg (u : ℝ) (ok : |u| * L≤1) : (∑ B∈S,exp (u*f B))/S.card≤exp (b*(u*L)^2) :=
    centered_exponential E b w pos ok room dif
  have up := mg t (by rwa [abs_of_nonneg tp])
  have down := mg (-t) (by rwa [abs_neg,abs_of_nonneg tp])
  have pt (B : Finset V) (bad : B∈D) : exp (t*τ)≤exp (t*f B)+exp (-t*f B) := by
    have q : τ≤|f B| := (mem_filter.mp bad).2
    by_cases sign : 0≤f B
    · rw [abs_of_nonneg sign] at q
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left q tp)).trans (by linarith [exp_pos (-t*f B)])
    · rw [abs_of_neg (lt_of_not_ge sign)] at q
      have bound := exp_le_exp.mpr (mul_le_mul_of_nonneg_left q tp)
      rw [mul_neg,←neg_mul] at bound
      linarith only [bound,(exp_pos (t*f B))]
  have total : (D.card:ℝ)*exp (t*τ)≤∑ B∈S,(exp (t*f B)+exp (-t*f B)) := by
    calc _ = ∑ _B∈D,exp (t*τ) := by simp
         _ ≤ _ := sum_le_sum pt
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have frac := div_le_div_of_nonneg_right total (show (0:ℝ)≤S.card by positivity)
  rw [sum_add_distrib,add_div,mul_div_right_comm] at frac
  simp only [neg_mul,even_two.neg_pow] at down frac
  change (D.card:ℝ)/S.card≤2*exp (b*(t*L)^2-t*τ)
  rw [exp_sub,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [frac,up,down]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.deviations
#print axioms Green51CrossSumProfiles.exchange_tail
