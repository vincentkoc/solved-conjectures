import Green39HalfExpansion
import Green39ExpandingSourceWitness
import Green39AbelianExpansionWindow

/-! # Stronger mixed-sumset obstruction and the two centre-selection conventions in Green 39 -/

open Real Finset Filter Topology Green39MinimumMixedCover Green39SmallSumsetCoverTail Green39ExpandingSourceWitness
open Green39PrimeAffineThreshold Green39IndependentSliceProbability Green39AdaptiveAffineHoles
open Green39SharpAffineHoles Green39TypicalDifferenceSet Green39AbelianExpansionWindow
open scoped Classical Pointwise

namespace Green39HalfExpansionConsequences

theorem mixed_window {d a b : ℝ} (dp : 0<d) (dq : d<1/2) (ap : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      chance (fun A : Finset G => ¬inWindow d b k A) k ≤ 2/(k:ℝ)+4*exp (-(a-1)*log k) := by
  filter_upwards [Green39HalfExpansion.lower_rate dp dq,Green39AbelianCriticalBlocks.upper_rate ap ab] with k lo hi
  intro G _ _ eq
  obtain ⟨T,U,ku,sz,miss⟩ := hi G eq
  let l := ⌊d*k*log k⌋₊
  have sub := chance_mono k (P:=fun A : Finset G => ¬inWindow d b k A)
    (Q:=fun A => smallMixedCover k l A ∨ A+T≠univ) (by
      intro A h
      by_cases bad : smallMixedCover k l A
      · exact Or.inl bad
      apply Or.inr
      intro cov
      exact h (minimum_bounds A bad ⟨T,U,cov,ku,sz⟩))
  exact sub.trans ((chance_or k _ _).trans (add_le_add (lo G eq) miss))


theorem source_gap_limit {β : ℝ} (bp : 0<β) (bq : β<1/2) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)
      - restricted β p) atTop (𝓝 0) := by
  have top := sqrt_top.comp prime_order_top
  have inv : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ (inv.comp top)
  · filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (source_gap (C:=100) (Nat.sqrt_le_self _) β).1
  · filter_upwards [top.eventually (Green39HalfExpansion.lower_rate bp bq)] with p rate
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact (source_gap (C:=100) (Nat.sqrt_le_self _) β).2.trans
      (rate (ZMod p.val) (by simp))

theorem green_39_iff {β : ℝ} (bp : 0<β) (bq : β<1/2) :
    (Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ))
      atTop (𝓝 1)) ↔ Tendsto (restricted β) atTop (𝓝 1) := by
  have gap := source_gap_limit bp bq
  constructor
  · intro h
    have h' := h.sub gap
    simpa only [sub_zero,Pi.sub_apply,sub_sub_cancel] using h'
  · intro h
    have h' := gap.add h
    simpa only [zero_add,Pi.add_apply,sub_add_cancel] using h'


#print axioms mixed_window
#print axioms source_gap_limit
#print axioms green_39_iff

end Green39HalfExpansionConsequences
