import Green39DirectionMenuTransition

/-! # The least number of prescribed directions at fixed confidence -/

open Filter Topology Real Finset Green39PrimeAffineThreshold Green39RelativeDirectionFrequency
open Green39OptimalDirectionCatalogue Green39DirectionMenuTransition Green39PrescribedDirectionUnion

open scoped Classical

namespace Green39DirectionConfidenceCost

noncomputable def payoff (c : ℝ) (p : Prime) (n : ℕ) := best c (fun _ => n) p

theorem mono (c : ℝ) (p : Prime) {i j : ℕ} (le : i≤j) : payoff c p i≤payoff c p j := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨D,nz,sz,eq⟩ := attained c (fun _ => i) p
  have hd : D∈catalogues p.val j := mem_filter.mpr ⟨mem_powerset.mpr (fun d h => mem_erase.mpr ⟨nz d h,mem_univ d⟩),sz.trans le⟩
  exact eq.le.trans (le_sup' (f:=Green39PrescribedDirectionUnion.probability p c) hd)

noncomputable def minimum (c ρ : ℝ) (p : Prime) : ℕ :=
  if h : ∃ n, ρ≤payoff c p n then Nat.find h else 0

private theorem realizes {c ρ : ℝ} {p : Prime} (exists' : ∃ n,ρ≤payoff c p n) :
    ρ≤payoff c p (minimum c ρ p) := by
  rw [minimum,dif_pos exists'];exact Nat.find_spec exists'

private theorem at_most {c ρ : ℝ} {p : Prime} {n : ℕ} (win : ρ≤payoff c p n) : minimum c ρ p ≤ n := by
  have exists' : ∃ j,ρ≤payoff c p j := ⟨n,win⟩
  rw [minimum,dif_pos exists'];exact Nat.find_min' exists' win

theorem fixed_confidence {c ρ : ℝ} (rare : 8*exp (-c)<1) (rp : 0<ρ) (ro : ρ<1) :
    Tendsto (fun p : Prime => (minimum c ρ p:ℝ)/scale c p) atTop (𝓝 (-log (1-ρ))) := by
  let θ := -log (1-ρ)
  have pos : 0<θ := neg_pos.mpr (log_neg (sub_pos.mpr ro) (by linarith))
  have atθ : exp (-θ)=1-ρ := by dsimp [θ];rw [neg_neg,exp_log (sub_pos.mpr ro)]
  have high (x : ℝ) (bigger : θ<x) : ∀ᶠ p : Prime in atTop,ρ<payoff c p (budget c x p) := by
    have h := exp_lt_exp.mpr (neg_lt_neg bigger)
    rw [atθ] at h
    exact (optimal_menu rare (pos.trans bigger).le).eventually_const_lt (by linarith)
  have eligible : ∀ᶠ p : Prime in atTop,∃ n, ρ≤payoff c p n := by
    filter_upwards [high (θ+1) (by linarith)] with p h
    exact ⟨_,h.le⟩
  apply tendsto_order.2
  constructor
  · intro y small
    obtain ⟨x,yx,xt⟩ := exists_between (max_lt small pos)
    have xp := (le_max_right y 0).trans_lt yx
    have lower := exp_lt_exp.mpr (neg_lt_neg xt)
    rw [atθ] at lower
    have low : ∀ᶠ p : Prime in atTop,payoff c p (budget c x p)<ρ :=
      (optimal_menu rare xp.le).eventually_lt_const (by linarith)
    filter_upwards [eligible,low] with p ex bad
    have strict : budget c x p < minimum c ρ p := by
      by_contra! reverse
      exact (not_lt_of_ge ((realizes ex).trans (mono c p reverse))) bad
    have sz : (budget c x p:ℝ)+1 ≤ minimum c ρ p := by exact_mod_cast Nat.succ_le_of_lt strict
    apply ((le_max_left y 0).trans_lt yx).trans
    exact (lt_div_iff₀ (scale_pos c p)).mpr ((Nat.lt_floor_add_one (x*scale c p)).trans_le sz)
  · intro y big
    obtain ⟨x,tx,xy⟩ := exists_between big
    filter_upwards [high x tx] with p won
    apply lt_of_le_of_lt _ xy
    apply (div_le_iff₀ (scale_pos c p)).mpr
    exact (Nat.cast_le.mpr (at_most won.le)).trans (Nat.floor_le (mul_nonneg (pos.trans tx).le (scale_pos c p).le))

#print axioms fixed_confidence

end Green39DirectionConfidenceCost
