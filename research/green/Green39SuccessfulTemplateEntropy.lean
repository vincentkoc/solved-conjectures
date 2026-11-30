import Green39NearPeriodAddition
import Green39TemplateCatalogueEntropy
import Green39AllTemplateEntropy

/-!
# Rarity of useful fixed templates on the prime square-root slice

A template is useful when a uniform sample of exactly floor(sqrt p) points completes
a cover with probability at least ρ. The counts below are over all templates of the
prescribed size, without identifying translates or dilates.
-/

open Finset Real Filter Topology Green39SuccessfulTemplateCount Green39TemplateBudgetScale
open Green39AllTemplateEntropy Green39PrimeAffineThreshold Green39AdaptiveAffineHoles
open Green39CouponWindowScale

namespace Green39SuccessfulTemplateEntropy

noncomputable def count (ρ c : ℝ) (p : Prime) : ℕ :=
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  (useful p.val p.val.sqrt (budget c p.val.sqrt) ρ).card

noncomputable def fraction (ρ c : ℝ) (p : Prime) : ℝ :=
  (count ρ c p:ℝ)/p.val.choose (budget c p.val.sqrt)

theorem catalogue_order {ρ c : ℝ} (rp : 0<ρ) (ro : ρ<1) (slack : -log (1-ρ)<c) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ᶠ p : Prime in atTop, let k := p.val.sqrt
      A*(k:ℝ)*log k < log (count ρ c p) ∧ log (count ρ c p) ≤ B*k*log k := by
  let a := (-log (1-ρ)+c)/2
  have start : -log (1-ρ)<a := by dsimp [a];linarith
  have gap : a<c := by dsimp [a];linarith
  let A := (c-a)/2
  have ap : 0<A := by dsimp [A];linarith
  have left := Green39TemplateCatalogueEntropy.lower (ρ:=ρ) ro start gap
    (show A<c-a by dsimp [A];linarith)
  obtain ⟨B,bp,right⟩ := Green39TemplateCatalogueEntropy.upper c ρ rp
  have kt := sqrt_top.comp prime_order_top
  refine ⟨A,B,ap,bp,?_⟩
  filter_upwards [kt.eventually left,kt.eventually right] with p l r
  let : Fact p.val.Prime := ⟨p.property⟩
  exact ⟨l p.val rfl,r p.val rfl⟩

theorem rarity {ρ c : ℝ} (rp : 0<ρ) (ro : ρ<1) (slack : -log (1-ρ)<c) :
    Tendsto (fun p : Prime => log (fraction ρ c p)/normalizer p.val.sqrt)
      atTop (𝓝 (-1)) := by
  let K := fun p : Prime => p.val.sqrt
  have kt : Tendsto K atTop atTop := sqrt_top.comp prime_order_top
  obtain ⟨A,B,ap,bp,sand⟩ := catalogue_order rp ro slack
  have lg := log_top.comp kt
  have pos := kt.eventually_ge_atTop (1:ℕ)
  have lp := lg.eventually_gt_atTop (0:ℝ)
  have nz : ∀ᶠ p : Prime in atTop, 0<count ρ c p := by
    filter_upwards [sand,pos,lp] with p ⟨lo,_⟩ kp ll
    have kr : 0<(K p:ℝ) := by exact_mod_cast kp
    have high : 0<log (count ρ c p) := (mul_pos (mul_pos ap kr) ll).trans lo
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at high
    exact high.false
  have upper := tendsto_const_nhds.div_atTop (a:=B) lg
  have negligible : Tendsto (fun p : Prime => log (count ρ c p)/normalizer (K p)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ upper
    · filter_upwards [nz] with p nn
      have v := log_nonneg (show (1:ℝ)≤count ρ c p by exact_mod_cast nn)
      exact div_nonneg v (by unfold normalizer;positivity)
    · filter_upwards [sand,pos,lp] with p ⟨_,hi⟩ kp ll
      have kr : 0<(K p:ℝ) := by exact_mod_cast kp
      change 0<log (K p) at ll
      change log (count ρ c p)/((K p:ℝ)*(log (K p))^2) ≤ B/log (K p)
      rw [div_le_div_iff₀ (by positivity) ll]
      calc
        _ ≤ (B*K p*log (K p))*log (K p) := mul_le_mul_of_nonneg_right hi ll.le
        _ = _ := by ring
  have diff := negligible.sub (total c)
  simp only [zero_sub] at diff
  apply diff.congr'
  filter_upwards [nz,kt.eventually (range_budget c)] with p npos ⟨_,_,half⟩
  have fit : budget c (K p)≤p.val := by have := Nat.sqrt_le' p.val;change (K p)^2≤p.val at this;omega
  have nc : (count ρ c p:ℝ)≠0 := by exact_mod_cast npos.ne'
  have nd : (p.val.choose (budget c (K p)):ℝ)≠0 := by exact_mod_cast (Nat.choose_pos fit).ne'
  change log (count ρ c p)/_ - log (p.val.choose (budget c (K p)))/_ = _
  rw [← sub_div,← log_div nc nd]
  rfl

#print axioms catalogue_order
#print axioms rarity

end Green39SuccessfulTemplateEntropy
