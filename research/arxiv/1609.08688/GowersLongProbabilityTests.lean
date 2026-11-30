import GowersLongWeightedDefect
import GowersLongEntropyEquivalence

/-! # A probability-law characterization of the three-halves conjecture -/

open Finset Filter Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def shannon {A : Type*} [Fintype A] (w : A → ℝ) := -weightedMass w

def AllProbabilityTests : Prop :=
  ∀ {m n : ℕ} (t : Fin m → Fin 3 → Fin n), (∀ a b, a < b → lt₂ (t a) (t b)) →
    ∀ w : Fin m → ℝ, (∀ a, 0 ≤ w a) → ∑ a, w a = 1 →
      2*shannon w ≤ ∑ j, shannon (marginalSum (fun a => t a j) w)

theorem real_weight_inequality (tests : AllWordTests) {m n : ℕ}
    (t : Fin m → Fin 3 → Fin n) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) : weightedDefect t w ≤ 0 := by
  have natTest (z : Fin m → ℕ) : weightedDefect t (fun a => (z a:ℝ)) ≤ 0 := by
    obtain ⟨v,hv⟩ := realize_weights z
    have h := tests t ht v
    simpa only [word_defect_eq,hv] using h
  let z (r : ℕ) (a : Fin m) := ⌊w a * r⌋₊
  let approx (r : ℕ) (a : Fin m) := (r:ℝ)⁻¹*(z r a:ℝ)
  have lim : Tendsto approx atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simpa only [approx,z,div_eq_inv_mul,Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (hw a)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply le_of_tendsto ((weighted_continuous t).continuousAt.tendsto.comp lim)
  apply Eventually.of_forall
  intro r
  change weightedDefect t (fun a => (r:ℝ)⁻¹*(z r a:ℝ)) ≤ 0
  rw [weighted_homogeneous]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (natTest _)

private theorem prob_iff_defect {m n : ℕ} (t : Fin m → Fin 3 → Fin n) (w : Fin m → ℝ)
    (hw : ∑ a, w a = 1) : weightedDefect t w ≤ 0 ↔
      2*shannon w ≤ ∑ j, shannon (marginalSum (fun a => t a j) w) := by
  simp only [weightedDefect,hw,Real.log_one,mul_zero,sub_zero,shannon,sum_neg_distrib]
  constructor <;> intro h <;> linarith only [h]

theorem original_iff_probability_tests :
    (type_of% Arxiv.«1609.08688».maximalLength_le_strong) ↔ AllProbabilityTests := by
  rw [original_iff_word_tests]
  constructor
  · intro h m n t ht w hw hs
    exact (prob_iff_defect t w hs).mp (real_weight_inequality h t ht w hw)
  · intro test m n k t ht v
    rw [word_defect_eq]
    let z (a : Fin m) : ℝ := occurrences v a
    have total : ∑ a, z a = (k:ℝ) := by dsimp [z]; exact_mod_cast total_occurrences v
    by_cases hk : k=0
    · subst k
      have zero (a : Fin m) : occurrences v a = 0 := by
        simp [occurrences,Fintype.card_subtype]
      simp only [zero,Nat.cast_zero,weightedDefect,weightedMass,marginalSum,sum_const_zero,
        zero_mul,sub_zero,mul_zero,le_refl]
    · have pk : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      let w (a : Fin m) := (k:ℝ)⁻¹*z a
      have hw (a : Fin m) : 0 ≤ w a := mul_nonneg (inv_nonneg.mpr pk.le) (Nat.cast_nonneg _)
      have hs : ∑ a, w a = 1 := by simp only [w,← mul_sum,total,inv_mul_cancel₀ pk.ne']
      have h := (prob_iff_defect t w hs).mpr (test t ht w hw hs)
      change weightedDefect t (fun a => (k:ℝ)⁻¹*z a) ≤ 0 at h
      rw [weighted_homogeneous] at h
      exact nonpos_of_mul_nonpos_right h (inv_pos.mpr pk)

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.real_weight_inequality
#print axioms Arxiv.«1609.08688».TypeClasses.original_iff_probability_tests
