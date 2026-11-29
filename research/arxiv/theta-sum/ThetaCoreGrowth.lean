import ThetaComplementaryHardyRows
import ThetaRelativeOvershoot

/-! The exact original pointwise growth criterion on the complementary rows. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaCoreGrowth
open ThetaComplementaryHardyRows ThetaPairedRowExcision ThetaSignedRowRemainder
open ThetaRelativeOvershoot ThetaPrefixVariationOrder ThetaEvenRowTransfer

def terminal (p : ℕ) : ℝ := subtotal p (fun _ => 0) (core p)
def center (p : ℕ) : ℝ := (p : ℝ)*log p/4
def Growth : Prop := ∀ n : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  (n : ℝ)*p < terminal p+center p

theorem terminal_estimate {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
      |(S p : ℝ)-terminal p-center p| ≤ 3*p+164*(p : ℝ)^(15/16+δ) := by
  filter_upwards [core_error hδ] with p h hp ho
  simpa only [sum_const_zero,sub_zero,Nat.cast_zero,mul_zero,add_zero,terminal,center] using
    h hp ho 0 (by simp) (fun _ => 0) (by simp)

theorem nonpositive : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → S p ≤ 0 →
    terminal p ≤ -center p+3*p+164*(p : ℝ)^(31/32 : ℝ) := by
  filter_upwards [terminal_estimate (δ:=1/32) (by norm_num)] with p h hp ho hS
  have he := (abs_le.mp (h hp ho)).1
  have hs : (S p : ℝ) ≤ 0 := by exact_mod_cast hS
  norm_num at he
  linarith only [he,hs]

theorem exact_growth : (type_of% @Arxiv.«2501.03234».conjecture_4_4) ↔ Growth := by
  have he : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
      |(S p : ℝ)-terminal p-center p| ≤ 5*p := by
    filter_upwards [unit_error] with p h hp ho
    simpa only [sum_const_zero,sub_zero,terminal,center] using
      h hp ho 0 (by simp) (fun _ => 0) (by simp)
  constructor
  · intro h n
    filter_upwards [h (n+5),he] with p h₁ h₂ hp ho
    have hs : ((n : ℝ)+5)*p < (S p : ℝ) := by exact_mod_cast h₁ hp ho
    linarith only [hs,(abs_le.mp (h₂ hp ho)).2]
  · intro h n
    filter_upwards [h (n+5),he] with p h₁ h₂ hp ho
    have hs := h₁ hp ho
    push_cast at hs
    have h : (n : ℝ)*p < S p := by linarith only [hs,(abs_le.mp (h₂ hp ho)).1]
    exact_mod_cast h

def CoreOvershoot : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
  ∀ t : ℕ, t*t ≤ p → -subtotal p (approx p (fun _ => t)) (core p)-center p ≤ C*p

private lemma compare : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p → ∀ t : ℕ, t*t ≤ p →
    |(part p 1 t-part p 0 t)-(-subtotal p (approx p (fun _ => t)) (core p)-center p)| ≤ 5*p := by
  filter_upwards [unit_error] with p h hp ho t ht
  let : Fact p.Prime := ⟨hp⟩
  let F := approx p (fun _ => t)
  have hh := h hp ho t ht F (fun i _ => by
    change |(ThetaSubtractivePrefixCost.ecf t i p : ℝ)| ≤ (t : ℝ)
    exact_mod_cast ThetaSubtractivePrefixCost.depth_bound t i p)
  have hl := signed_difference (Nat.odd_iff.mp ho) F
  change part p 1 t-part p 0 t=(∑ i ∈ evenRows p,F i)-(S p : ℝ) at hl
  rw [hl]
  change |(∑ i ∈ evenRows p,F i)-(S p : ℝ)-(-subtotal p F (core p)-center p)| ≤ _
  rw [show (∑ i ∈ evenRows p,F i)-(S p : ℝ)-(-subtotal p F (core p)-center p)=
      -((S p : ℝ)-(∑ i ∈ evenRows p,F i)-subtotal p F (core p)-(p : ℝ)*log p/4) by unfold center;ring,
    abs_neg]
  exact hh

theorem linear_iff : Linear ↔ CoreOvershoot := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+5,by positivity,?_⟩
    filter_upwards [compare] with p hc hp ho t ht
    linarith only [h p hp ho t ht,(abs_le.mp (hc hp ho t ht)).1]
  · rintro ⟨C,hC,h⟩
    apply iff_relative.mpr
    refine ⟨49152*(C+5),by positivity,?_⟩
    filter_upwards [compare,baseline,h] with p hc hb he hp ho t ht
    obtain ⟨hbase,hpos⟩ := hb hp ho t ht
    have hdiff := (abs_le.mp (hc hp ho t ht)).2
    have hlin : part p 1 t-part p 0 t ≤ (C+5)*p := by linarith only [hdiff,he hp ho t ht]
    have hscale := zero_lt_one.trans_le (scale_one hp.pos)
    have hbig := mul_le_mul_of_nonneg_left hbase (show 0 ≤ C+5 by positivity)
    have hh : (C+5)*p ≤ (49152*(C+5))/scale p*part p 0 t := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hscale]
      linarith only [hbig]
    unfold ratio
    rw [div_le_iff₀ hpos,add_mul,one_mul]
    linarith only [hlin,hh]

#print axioms exact_growth
#print axioms terminal_estimate
#print axioms nonpositive
#print axioms linear_iff
end Arxiv.«2501.03234».ThetaCoreGrowth
