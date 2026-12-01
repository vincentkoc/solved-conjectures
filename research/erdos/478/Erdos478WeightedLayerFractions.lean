import Erdos478RepresentativeThinning
import Erdos478FixedSamplePairMass

/-! Split an independently retained sample by its size. Conditional on
each size the law is uniform on that layer. -/
open Finset
open scoped Classical
namespace Erdos478.SampledRepeats
open IndexRestrictions FiberLogSurvival BirthdayBounds
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def event (P : Finset α → Prop) (A : Finset α) : ℝ := if P A then 1 else 0

noncomputable def fractionIn (V : Finset α) (P : Finset α → Prop) (h : ℕ) : ℝ :=
  (layer V P h).card/(V.card.choose h : ℝ)

omit [DecidableEq α] in
theorem event_layers (V : Finset α) (P : Finset α → Prop) (x : ℝ) :
    weighted V x (event P)=average V.card x (fractionIn V P) := by
  classical
  have fits (J : Finset α) (hJ : J∈V.powerset) : J.card∈range (V.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hJ)))
  rw [weighted,←sum_fiberwise_of_maps_to fits,average]
  apply sum_congr rfl
  intro h hh
  have den : (V.card.choose h : ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hh))).ne'
  rw [←powersetCard_eq_filter]
  calc
    _ = ∑ J∈V.powersetCard h,if P J then x^h*(1-x)^(V.card-h) else 0 := by
      apply sum_congr rfl
      intro J hJ
      simp only [subsetWeight,(mem_powersetCard.mp hJ).2,event,mul_ite,mul_one,mul_zero]
    _ = ((layer V P h).card : ℝ)*(x^h*(1-x)^(V.card-h)) := by
      rw [←sum_filter]
      simp [layer]
    _ = _ := by unfold fractionIn weight;field_simp

omit [DecidableEq α] in
theorem weighted_free (V : Finset α) (f : α → β) (x : ℝ) :
    weighted V x (freeIndicator f)=mixture V f x := by
  rw [←layer_average]
  let P (A : Finset α) := Set.InjOn f (A : Set α)
  have leq (j : ℕ) : layer V P j=collisionFree V f j := by
    ext A
    simp only [layer,collisionFree,mem_filter,mem_powersetCard,P]
  have eq : fractionIn V P=survival V f := by
    funext j
    simp only [fractionIn,survival,leq]
  rw [←eq,←event_layers]
  congr 1
  funext A
  by_cases inj : Set.InjOn f (A : Set α) <;> simp [freeIndicator,event,P,inj]

theorem fraction_antitone (V : Finset α) (P : Finset α → Prop)
    (down : ∀ {A B : Finset α}, A⊆B → P B → P A) {i h : ℕ} (le : i≤h) (fits : h≤V.card) :
    fractionIn V P h≤fractionIn V P i := by
  have big : (0:ℝ)<V.card.choose h := by exact_mod_cast Nat.choose_pos fits
  have small : (0:ℝ)<V.card.choose i := by exact_mod_cast Nat.choose_pos (le.trans fits)
  apply (div_le_div_iff₀ big small).mpr
  exact_mod_cast hereditary_layer_count V P down le fits

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.event_layers
#print axioms Erdos478.SampledRepeats.weighted_free
#print axioms Erdos478.SampledRepeats.fraction_antitone
