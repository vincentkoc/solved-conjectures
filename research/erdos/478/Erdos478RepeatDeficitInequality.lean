import Erdos478SampledDeficitTransform
import Erdos478MultiplicativeLayerTransfer

/-! Finite fixed-size lower tail for repeat indices in an arbitrary
labelled population. The estimate uses its actual ordered pair count. -/
open Finset
open scoped Classical
namespace Erdos478.SampledRepeats
open IndexRestrictions FiberLogSurvival BirthdayBounds
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem repeats_mono (f : α → β) {A B : Finset α} (sub : A⊆B) : repeats A f≤repeats B f := by
  have loss : (B.image f).card≤(A.image f).card+(B\A).card := calc
    _ = ((A.image f)∪((B\A).image f)).card := by rw [←image_union,union_sdiff_of_subset sub]
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset sub] at loss
  unfold repeats
  have ab := card_le_card sub
  omega

noncomputable def timeScale (V : Finset α) (f : α → β) (h : ℕ) : ℝ :=
  Real.sqrt (pairMass (V.image f) (excess V f))*((h:ℝ)/V.card)

theorem fixed_deficit_bound (V : Finset α) (f : α → β) (r h : ℕ) (ph : 0<h) (fits : h≤V.card)
    (mass : 0<pairMass (V.image f) (excess V f)) {e y : ℝ}
    (pe : 0<e) (se : e<1) (py : 0≤y) (sy : y<1) :
    let t := timeScale V f h
    e*fractionIn V (fun J ↦ repeats J f≤r) h*(1-y)^r ≤
      (1+(1-e)*y*t)*Real.exp (-((1-e)*y*t)) := by
  let P (J : Finset α) := repeats J f≤r
  let s := fractionIn V P
  let x := (1-e)*((h:ℝ)/V.card)
  have hn : (0:ℝ)<V.card := by exact_mod_cast ph.trans_le fits
  have hh : (0:ℝ)<h := by exact_mod_cast ph
  have hx : 0≤x := mul_nonneg (by linarith) (div_nonneg hh.le hn.le)
  have xf : x≤1 := by
    calc
      _ ≤ 1*((h:ℝ)/V.card) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hh.le hn.le)
      _ ≤ 1 := by rw [one_mul];exact (div_le_one hn).2 (by exact_mod_cast fits)
  have ecalc : 1-(V.card:ℝ)*x/h=e := by dsimp [x];field_simp;ring
  have sep := transfer_small_tail (N:=V.card) s ph fits hx xf
    (fun j _ ↦ by dsimp [s,fractionIn];positivity)
    (fun j jh ↦ fraction_antitone V P (fun sub le ↦ (repeats_mono f sub).trans le) jh fits)
  rw [ecalc] at sep
  have xy : x*y<1 := (mul_le_mul_of_nonneg_right xf py).trans_lt (by simpa using sy)
  have tr := threshold_transform V f r hx xf py sy.le
  rw [mixture_eq_product V f xy] at tr
  have env := intrinsic_upper (V.image f) (excess V f) mass (mul_nonneg hx py) xy
  have param : Real.sqrt (pairMass (V.image f) (excess V f))*(x*y)=(1-e)*y*timeScale V f h := by
    unfold x timeScale;ring
  rw [param] at env
  exact ((mul_le_mul_of_nonneg_right sep (pow_nonneg (sub_nonneg.mpr sy.le) r)).trans tr).trans env

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.repeats_mono
#print axioms Erdos478.SampledRepeats.fixed_deficit_bound
