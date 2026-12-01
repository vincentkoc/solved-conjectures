import Erdos478CollisionFreeSubsetCounts
import Erdos478BernoulliPairEnergy

open Finset
open scoped BigOperators Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def excess (V : Finset α) (f : α → β) (y : β) : ℕ := (fiber V f y).card - 1

omit [DecidableEq α] in
theorem occupied_card (V : Finset α) (f : α → β) {y : β} (hy : y ∈ V.image f) :
    (fiber V f y).card = excess V f y + 1 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hn := card_pos.mpr (show (fiber V f (f v)).Nonempty from ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩)
  unfold excess
  omega

omit [DecidableEq α] in
theorem sum_fiber_sizes (V : Finset α) (f : α → β) :
    ∑ y ∈ V.image f, (fiber V f y).card = V.card := by
  change ∑ y ∈ V.image f, (V.filter fun v => f v = y).card = V.card
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun v hv => mem_image_of_mem f hv)]

theorem odds_product (V : Finset α) (f : α → β) (z : ℝ) :
    ∏ y ∈ V.image f, (1+(fiber V f y).card*z) =
      ∑ h ∈ range (V.card+1), (collisionFree V f h).card * z^h := by
  let B := V.image f
  let w (A : Finset β) : ℝ := (∏ y ∈ A, ((fiber V f y).card : ℝ))*z^A.card
  have gen : ∏ y ∈ B, (1+(fiber V f y).card*z) = ∑ A ∈ B.powerset, w A := by
    simp only [w, add_comm (1 : ℝ), prod_add, prod_const, one_pow, mul_one, prod_mul_distrib, card_eq_sum_ones]
  have into (A : Finset β) (ha : A ∈ B.powerset) : A.card ∈ range (V.card+1) := by
    have le := (card_le_card (mem_powerset.mp ha)).trans (card_image_le (s := V) (f := f))
    simpa only [mem_range, Nat.lt_succ_iff] using le
  rw [gen, ←sum_fiberwise_of_maps_to into w]
  apply sum_congr rfl
  intro h _
  rw [←powersetCard_eq_filter,free_sections V f B (fun _ hx => mem_image_of_mem f hx),Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro A ha
  simp only [w,Nat.cast_prod,(mem_powersetCard.mp ha).2]

noncomputable def mixture (V : Finset α) (f : α → β) (x : ℝ) : ℝ :=
  ∑ h ∈ range (V.card+1), (collisionFree V f h).card * (x^h * (1-x)^(V.card-h))

theorem mixture_eq_product (V : Finset α) (f : α → β) {x : ℝ} (h1 : x < 1) :
    mixture V f x = bernoulliFree (V.image f) (excess V f) x := by
  let a := 1-x
  have a0 : a ≠ 0 := by dsimp [a];linarith
  have layer (h : ℕ) (hh : h ∈ range (V.card+1)) :
      a^V.card * (x/a)^h = x^h * a^(V.card-h) := by
    have le : h ≤ V.card := by simpa only [mem_range,Nat.lt_succ_iff] using hh
    nth_rw 1 [← Nat.sub_add_cancel le]
    rw [pow_add,div_pow]
    field_simp
  have scale : mixture V f x = a^V.card * (∑ h ∈ range (V.card+1), (collisionFree V f h).card*(x/a)^h) := by
    rw [mixture,mul_sum]
    apply sum_congr rfl
    intro h hh
    rw [mul_left_comm (a^V.card),layer h hh]
  rw [scale,← odds_product,←sum_fiber_sizes V f,←prod_pow_eq_pow_sum,←prod_mul_distrib,bernoulliFree]
  apply prod_congr rfl
  intro y hy
  rw [occupied_card V f hy,pow_succ,Nat.cast_add_one]
  change 1-x ≠ 0 at a0
  dsimp [a]
  field_simp [a0]
  ring

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.odds_product
#print axioms Erdos478.FiberLogSurvival.mixture_eq_product
