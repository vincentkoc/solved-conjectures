import Green53SimultaneousSectionCovers
import Green53ForcedZeroSections

/-! # Affine-coset size throughout the wider radius window -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
  Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical

def section_geometry {K n : ℕ} (b : Fin K→Frame n) : Prop :=
  ∀ s R,3≤ s → n+s=2*(R+1) → section_scale K*2^((K-1)*s)≤n →
    ∀ (c : Fin K→Cube n) (T : Finset (Cube n)),2*T.card<2^(n/4) →
      codimension_budget K s≤n-radius_dimension b c R T ∧ n-radius_dimension b c R T≤K*s

theorem geometric_comparison {K n : ℕ} (hk : 2≤K) {b : Fin K→Frame n}
    (cap : exact_caps b) (good : all_words b) : section_geometry b := by
  intro s R hs rad schedule c T few
  obtain ⟨sc,space,_⟩ := section_budget hk hs schedule
  have pos := budget_pos (by omega : 0<K) hs
  have upper := word_dimension (R:=R) (good s hs schedule) (by omega) (by omega) c T
  have lower := forced_dimension cap (sc.trans (Nat.div_le_self ..)) rad.ge
    (by omega : R≤n/2+n/cap_scale K) c T few
  omega

theorem cap_failure (K : ℕ) : ∀ᶠ n : ℕ in atTop,fail_share K n exact_caps≤(1/2:ℝ)^(n/8) := by
  filter_upwards [typical_caps K] with n cap
  have pos : (0:ℝ)<Fintype.card (Fin K→Frame n) := by exact_mod_cast Fintype.card_pos
  have bound : ((univ.filter fun b : Fin K→Frame n => ¬exact_caps b).card:ℝ)*2^(n/8)≤
      Fintype.card (Fin K→Frame n) := by exact_mod_cast cap
  unfold fail_share
  rw [div_pow,one_pow,div_le_div_iff₀ pos (by positivity),one_mul]
  exact bound

theorem section_rate {K : ℕ} (hk : 2≤K) : ∀ᶠ n : ℕ in atTop,
    fail_share K n section_geometry≤(1/2:ℝ)^(n/8)+((n:ℝ)+1)*(1/2:ℝ)^(n/2) := by
  filter_upwards [cap_failure K] with n cap
  exact (combine_tests (fun _ h h' => geometric_comparison hk h h')).trans (add_le_add cap (all_words_rate hk n))

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.section_geometry
#print axioms Green53SectionMaskCodimension.geometric_comparison
#print axioms Green53SectionMaskCodimension.cap_failure
#print axioms Green53SectionMaskCodimension.section_rate
