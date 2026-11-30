import Green39CyclicDepthWindow
import Green39PrimeAffineThreshold

/-! # Endpoint and interior laws on the host sampling convention -/

open Finset Filter Real Green39CyclicDepthWindow Green39DirectedGapMarks Green39IndependentSliceProbability
open scoped Classical Topology Pointwise

namespace Green39HoleWindowReadback

variable (p m t : ℕ → ℕ) [∀ u,NeZero (p u)] {c : ℝ}

theorem finite_depth (grow : Tendsto p atTop atTop) (inside : ∀ᶠ u in atTop, t u < m u)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c))
    {α : ℝ} (depth : Tendsto (fun u => (offset (m u) (t u):ℝ)/(p u).sqrt) atTop (𝓝 α)) :
    Tendsto (fun u => coverChance (p u) (p u).sqrt (m u) (t u)) atTop
      (𝓝 (exp (-(exp (-c)*(2-exp (-α)))))) := by
  apply window p m t grow inside center
  simpa only [Function.comp_def,neg_div] using continuous_exp.continuousAt.tendsto.comp depth.neg

theorem deep (grow : Tendsto p atTop atTop) (inside : ∀ᶠ u in atTop, t u < m u)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c))
    (depth : Tendsto (fun u => (offset (m u) (t u):ℝ)/(p u).sqrt) atTop atTop) :
    Tendsto (fun u => coverChance (p u) (p u).sqrt (m u) (t u)) atTop
      (𝓝 ((exp (-exp (-c)))^2)) := by
  have vanish := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp depth)
  have d : Tendsto (fun u => exp (-((offset (m u) (t u):ℕ):ℝ)/(p u).sqrt)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using vanish
  have h := window p m t grow inside center d
  rw [sub_zero,show -(exp (-c)*2) = -exp (-c)+ -exp (-c) by ring,exp_add,←pow_two] at h
  exact h

theorem endpoint (grow : Tendsto p atTop atTop) (inside : ∀ᶠ u in atTop, 0 < m u)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c)) :
    Tendsto (fun u => coverChance (p u) (p u).sqrt (m u) 0) atTop (𝓝 (exp (-exp (-c)))) := by
  have lim : Tendsto (fun u => (offset (m u) 0:ℝ)/(p u).sqrt) atTop (𝓝 0) := by
    simp [offset]
  have h := finite_depth p m (fun _ => 0) grow inside center lim
  norm_num at h
  exact h

/-- The fixed template certifies the host's adaptive event whenever it covers
and meets the supplied cardinality budget. -/
theorem source_bound {p k m t B : ℕ} [NeZero p] (fit : k≤p)
    (within : ((progression (1:ZMod p) m).erase (t:ZMod p)).card ≤ B) :
    coverChance p k m t ≤ (Green39.proportionCoverable p k B:ℝ) := by
  rw [Green39PrimeAffineThreshold.source_proportion fit]
  apply Green39TypicalDifferenceSet.chance_mono
  intro A success
  exact ⟨_,within,success⟩

#print axioms finite_depth
#print axioms deep
#print axioms endpoint
#print axioms source_bound

end Green39HoleWindowReadback
