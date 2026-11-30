import Green39EditEntropyScale

/-! # Necessity of a linear edit budget for typical useful fixed templates -/

open Finset Real Filter Topology Green39RunApproximationCount Green39TemplateBudgetScale
open Green39SuccessfulTemplateCount Green39CouponWindowScale
open scoped Classical

namespace Green39TemplateStabilitySharpness

/-- If the normalized edit budget lies below the available window slack, an
exponentially small fraction of useful templates have that approximation, even
allowing a sublinear number of intervals in a sample-independent prime direction. -/
theorem rare {c ρ β : ℝ} (ro : ρ<1) (nonnegative : 0≤β) (slack : β<c+log (1-ρ))
    {R E : ℕ → ℕ} (runs : Tendsto (fun k : ℕ => (R k:ℝ)/k) atTop (𝓝 0))
    (edits : Tendsto (fun k : ℕ => (E k:ℝ)/k) atTop (𝓝 β)) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      let U := useful p k (budget c k) ρ
      (((U ∩ family (R k) (E k)).card):ℝ) ≤ exp (-η*k*log k)*(U.card:ℝ) := by
  obtain ⟨b,beta_b,b_top⟩ := exists_between slack
  obtain ⟨x,b_x,x_top⟩ := exists_between b_top
  obtain ⟨y,x_y,y_top⟩ := exists_between x_top
  obtain ⟨a,start,upper⟩ := exists_between (show -log (1-ρ)<c-y by linarith only [y_top])
  let E' := fun k => E k+(budget (b-β) k-budget 0 k)
  have scaled : Tendsto (fun k : ℕ => (E' k:ℝ)/k) atTop (𝓝 b) := by
    have diff := difference (show 0≤b-β by linarith only [beta_b])
    have r := edits.add diff
    simpa [E', Nat.cast_add,add_div,add_sub_cancel] using r
  have thin := Green39EditEntropyScale.rate (nonnegative.trans_lt beta_b) b_x runs scaled
  have y_pos : 0<y := nonnegative.trans_lt (beta_b.trans (b_x.trans x_y))
  have rich := Green39TemplateCatalogueEntropy.lower ro start (by linarith : a<c)
    (by linarith : y<c-a)
  refine ⟨y-x,sub_pos.mpr x_y,?_⟩
  filter_upwards [thin,rich,eventually_ge_atTop (2:ℕ),log_top.eventually_gt_atTop (0:ℝ)]
    with k small large big lg
  intro p inst root U
  let S := family (p:=p) (R k) (E k)
  let B := family (p:=p) (R k) (E' k)
  have sub : S ⊆ B := by
    intro T h
    obtain ⟨d,nz,W,run,ed⟩ := Green39RunApproximationCount.mem.mp h
    exact Green39RunApproximationCount.mem.mpr ⟨d,nz,W,run,ed.trans (Nat.le_add_right ..)⟩
  have cap := small p root
  have abundance := large p root
  change log (B.card:ℝ)<x*k*log k at cap
  change y*k*log k<log (U.card:ℝ) at abundance
  have Upos : 0<(U.card:ℝ) := by
    by_contra! z
    have zero : (U.card:ℝ)=0 := le_antisymm z (Nat.cast_nonneg _)
    rw [zero,log_zero] at abundance
    have kr : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
    exact abundance.not_ge (le_of_lt (mul_pos (mul_pos y_pos kr) lg))
  have le : ((U ∩ S).card:ℝ) ≤ (B.card:ℝ) := by
    exact_mod_cast card_le_card ((inter_subset_right : U∩S ⊆ S).trans sub)
  apply le.trans
  by_cases empty : B.card=0
  · simp [empty, mul_nonneg (exp_pos _).le Upos.le]
  · have Bpos : 0<(B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
    have ln : log (B.card:ℝ) ≤ -(y-x)*k*log k+log (U.card:ℝ) := by linarith only [cap,abundance]
    have e := exp_le_exp.mpr ln
    rwa [exp_log Bpos,exp_add,exp_log Upos] at e

#print axioms rare

end Green39TemplateStabilitySharpness
