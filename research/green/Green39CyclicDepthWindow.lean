import Green39CriticalDeletionDepth
import Green39SquareSpacingBudget
import Green39DistantEndpointDecay
import Green39CriticalPunctureProfile
import Green39CyclicPunctureFrequency
import Green39ReflectedGapDepth

/-! # The cover law for one deletion at arbitrary depth in a cyclic interval -/

open Finset Filter Real Green39TrimmedTupleBounds Green39PuncturePointProbabilities
open Green39DirectedGapMarks Green39IndependentSliceProbability Green39UniformSpacingApproximation
open scoped Topology Classical Pointwise

namespace Green39CyclicDepthWindow

def offset (m t : ℕ) := min t (m-1-t)

noncomputable def coverChance (p k m t : ℕ) [NeZero p] : ℝ :=
  chance (fun A : Finset (ZMod p) => A+(progression 1 m).erase (t:ZMod p)=univ) k

theorem reflect (p k m t : ℕ) [NeZero p] (inside : t < m) :
    coverChance p k m t=coverChance p k m (offset m t) := by
  rcases le_total t (m-1-t) with a|a
  · simp [offset,min_eq_left a]
  · unfold coverChance chance offset
    rw [min_eq_right a,Green39ReflectedGapDepth.slice k inside]

/-- On the original uniform square-root slice, moving a single hole into the
interior changes the exponent continuously with its distance from the nearer end. -/
theorem window (p m t : ℕ → ℕ) [∀ u,NeZero (p u)] {c β : ℝ} (grow : Tendsto p atTop atTop)
    (inside : ∀ᶠ u in atTop, t u < m u)
    (center : Tendsto (fun u => (m u:ℝ)/(p u).sqrt-log ((p u).sqrt)) atTop (𝓝 c))
    (depth : Tendsto (fun u => exp (-((offset (m u) (t u):ℕ):ℝ)/(p u).sqrt)) atTop (𝓝 β)) :
    Tendsto (fun u => coverChance (p u) (p u).sqrt (m u) (t u)) atTop
      (𝓝 (exp (-(exp (-c)*(2-β))))) := by
  let k := fun u => (p u).sqrt
  let n := fun u => p u-k u
  let a := fun u => offset (m u) (t u)
  have kg : Tendsto k atTop atTop := Green39AdaptiveAffineHoles.sqrt_top.comp grow
  have fit (u) : k u ≤ p u := Nat.sqrt_le_self _
  have sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2 :=
    Eventually.of_forall fun u => ⟨Nat.sqrt_le' _,Nat.lt_succ_sqrt' _⟩
  have ai : ∀ᶠ u in atTop, a u < m u := inside.mono fun u h => (min_le_left ..).trans_lt h
  have near : ∀ᶠ u in atTop, 2*a u ≤ m u-1 := by
    filter_upwards [inside] with u h
    dsimp [a,offset]
    omega
  have cost := Green39SquareSpacingBudget.cost p k m a kg sq ai center
  have room (j : ℕ) : ∀ᶠ u in atTop, (j+2)*(m u+a u)<n u := (cost (j+2)).1
  have pen (j : ℕ) : Tendsto (fun u => penalty (k u+n u-1) (k u-1) (j*(m u+a u))) atTop (𝓝 0) := by
    simpa only [n,Nat.add_sub_of_le (fit _)] using (cost j).2
  have d : Tendsto (fun u => exp (-((a u:ℝ)/k u))) atTop (𝓝 β) := by
    simpa only [a,k,neg_div] using depth
  obtain ⟨base,full,adj⟩ := Green39CriticalDeletionDepth.scales p k m a kg sq ai center d
  have far := Green39DistantEndpointDecay.far k n m a kg ai near base full adj
  have law := Green39CriticalPunctureProfile.raw_points k n m a kg ai room base full adj far pen 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at law
  apply law.congr'
  filter_upwards [inside,ai,kg.eventually_ge_atTop 1,(cost 1).1] with u ht ha kp bounds
  have small : m u < p u := by omega
  rw [reflect (p u) (k u) (m u) (t u) ht]
  exact (Green39CyclicPunctureFrequency.cover kp (fit u) ha small).symm

#print axioms reflect
#print axioms window

end Green39CyclicDepthWindow
