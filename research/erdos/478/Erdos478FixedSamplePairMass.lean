import Erdos478InjectiveSampleMixtures
import Erdos478MonotoneSampleTransfer
import Erdos478FiniteBirthdayTail
import Erdos478RestrictionLayers

open Finset
open scoped Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds Erdos478.IndexRestrictions

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem survival_unit (V : Finset α) (f : α → β) {h : ℕ} (fits : h ≤ V.card) :
    0 ≤ survival V f h ∧ survival V f h ≤ 1 := by
  have count : (collisionFree V f h).card ≤ V.card.choose h :=
    (card_filter_le ..).trans_eq (card_powersetCard h V)
  have pos : (0 : ℝ) < V.card.choose h := by exact_mod_cast Nat.choose_pos fits
  unfold survival
  exact ⟨by positivity,(div_le_one pos).2 (by exact_mod_cast count)⟩

theorem survival_antitone (V : Finset α) (f : α → β) {i h : ℕ} (le : i ≤ h) (fits : h ≤ V.card) :
    survival V f h ≤ survival V f i := by
  have hq := hereditary_layer_count V (fun A => Set.InjOn f (A : Set α))
    (fun sub hB => hB.mono sub) le fits
  have eq (j : ℕ) : layer V (fun A => Set.InjOn f (A : Set α)) j = collisionFree V f j := by
    ext A
    simp only [layer,collisionFree,mem_filter,mem_powersetCard]
  rw [eq,eq] at hq
  have ph : (0 : ℝ) < V.card.choose h := by exact_mod_cast Nat.choose_pos fits
  have pi : (0 : ℝ) < V.card.choose i := by exact_mod_cast Nat.choose_pos (le.trans fits)
  unfold survival
  apply (div_le_div_iff₀ ph pi).2
  exact_mod_cast hq

omit [DecidableEq α] in
theorem layer_average (V : Finset α) (f : α → β) (x : ℝ) :
    average V.card x (survival V f) = mixture V f x := by
  unfold average mixture
  apply sum_congr rfl
  intro h hh
  have fits := Nat.le_of_lt_succ (mem_range.mp hh)
  have ph : (0 : ℝ) < V.card.choose h := by exact_mod_cast Nat.choose_pos fits
  rw [weight,survival]
  field_simp

theorem fixed_upper (V : Finset α) (f : α → β) {h : ℕ} {x g : ℝ} (fits : h ≤ V.card)
    (hx : 0 ≤ x) (h1 : x < 1) (pg : 0 < g) (sep : (V.card : ℝ)*x+g ≤ h) :
    survival V f h ≤ bernoulliFree (V.image f) (excess V f) x + V.card*x*(1-x)/g^2 := by
  rw [←mixture_eq_product V f h1,←layer_average]
  exact transfer_upper _ fits hx h1.le pg sep (fun _ hj => survival_unit V f hj)
    (fun _ _ hij hj => survival_antitone V f hij hj)

theorem fixed_lower (V : Finset α) (f : α → β) {h : ℕ} {x g : ℝ} (fits : h ≤ V.card)
    (hx : 0 ≤ x) (h1 : x < 1) (pg : 0 < g) (sep : (h : ℝ)+g ≤ V.card*x) :
    bernoulliFree (V.image f) (excess V f) x - V.card*x*(1-x)/g^2 ≤ survival V f h := by
  rw [←mixture_eq_product V f h1,←layer_average,sub_le_iff_le_add]
  exact transfer_lower _ fits hx h1.le pg sep (fun _ hj => survival_unit V f hj)
    (fun _ _ hij hj => survival_antitone V f hij hj)

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.fixed_upper
#print axioms Erdos478.FiberLogSurvival.fixed_lower
