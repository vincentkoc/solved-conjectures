import Green25LowerGrowthWitness
import Green25MonochromaticRothBound

/-! # Quantitative Roth bounds supply Green's lower-bound witness -/

open Asymptotics Filter Finset Real
open scoped Classical Topology

namespace Green25KelleyMekaTransfer

/-- The body of the lower question with its answer provided as an argument. -/
def LowerAnswer (w : ℕ → ℝ) : Prop :=
  (Green25.bestLower =o[atTop] w) ∧
  (∀ᶠ N in atTop, 1 ≤ w N ∧ w N ≤ N) ∧
  ∀ k : ℕ → ℕ, (∀ᶠ N in atTop, 1 ≤ k N ∧ k N ≤ N) ∧
    ((fun N => (k N : ℝ)) ≪ w) → ∀ᶠ N in atTop, Green25.Property25 (k N) N

theorem answer {a b c : ℝ} (hb : 0 < b) (hb1 : b < 1) (hba : b < a) (hc : 0 < c)
    (hr : (fun N => (Erdos3.r 3 N : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) * exp (-c * log N ^ a)) :
    LowerAnswer (Green25LowerGrowthWitness.budget b) := by
  refine ⟨Green25LowerGrowthWitness.dominates_log hb,
    Green25LowerGrowthWitness.valid hb1, ?_⟩
  rintro k ⟨hrange,hk⟩
  exact Green25MonochromaticRothBound.eventual hrange
    (Green25LowerGrowthWitness.product (hb.trans hba) hba hc hk hr)

/-- The canonical Kelley–Meka variant implies the existence of a witness,
without evaluating either upstream proof or its answer placeholder. -/
theorem from_canonical (h : type_of% @Erdos3.erdos_3.variants.kelley_meka) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ LowerAnswer (Green25LowerGrowthWitness.budget b) := by
  obtain ⟨a,ha,c,hc,hr⟩ := h
  let b := min (a/2) (1/2)
  have hb : 0 < b := lt_min (half_pos ha) (by norm_num)
  have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hba : b < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨b,hb,hb1,answer hb hb1 hba hc hr⟩

/-- The fraction of missing doubles for an arbitrary sequence of partitions
goes to zero, even for budgets at the same Roth exponent with a smaller
coefficient in the exponential. -/
theorem almost_all {a c t : ℝ} (ha : 0 < a) (htc : t < c)
    (hr : (fun N => (Erdos3.r 3 N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) * exp (-c * log N ^ a)))
    (P : ∀ N : ℕ, Finpartition (Icc 1 N))
    (hp : (fun N => (#(P N).parts : ℝ)) =O[atTop] fun N => exp (t * log N ^ a)) :
    (fun N => (#(Green25MissingDoubles.missing (Icc 1 N)
      ((P N).parts.biUnion restrictedSumset)) : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hsmall : (fun N : ℕ => exp (t * log N ^ a)) =o[atTop] fun N => exp (c * log N ^ a) := by
    apply Real.isLittleO_exp_comp_exp_comp.mpr
    simp_rw [← sub_mul]
    exact (tendsto_const_mul_atTop_of_pos (sub_pos.mpr htc)).mpr
      ((tendsto_rpow_atTop ha).comp Green25LowerGrowthWitness.log_scale)
  have hprod := (hp.trans_isLittleO hsmall).mul_isBigO hr
  apply IsBigO.trans_isLittleO _ (hprod.congr_right (fun N => by
    simp [neg_mul,exp_neg,mul_left_comm]))
  apply isBigO_of_le
  intro N
  change ‖(_ : ℝ)‖ ≤ ‖(#(P N).parts : ℝ) * (Erdos3.r 3 N : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (#(P N).parts : ℝ) * (Erdos3.r 3 N : ℝ) by positivity)]
  exact_mod_cast Green25MonochromaticRothBound.missing (P N)

end Green25KelleyMekaTransfer

#print axioms Green25KelleyMekaTransfer.answer
#print axioms Green25KelleyMekaTransfer.from_canonical
#print axioms Green25KelleyMekaTransfer.almost_all
