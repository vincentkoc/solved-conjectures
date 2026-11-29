import Erdos478UncappedCollisionMean
import Erdos478FixedCriticalPrimeFraction

/-! The same density-one set controls every short-window collision count and factorial image. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology PrimeSpacing WindowAverage EndpointSpacing
noncomputable section

def CollisionAccurate (p B : ℕ) (e : ℝ) :=
  ∀ a H : ℕ,0<a → a+H<p → H≤B → (pairEnergy p a H:ℝ)≤1+e*H

theorem collision_accurate_iff {p B : ℕ} {e : ℝ} (ep : 0≤e) :
    CollisionAccurate p B e ↔ maximalEnergy p B≤e := by
  constructor
  · intro all
    exact energy_le ep (fun H a hh hb ha endpt => (energy_iff hh ep).mpr (all a H ha endpt hb))
  · intro all a H ha endpt hb
    by_cases nz : 0<H
    · exact (energy_iff nz ep).mp ((collision_le_maximum nz hb ha endpt).trans all)
    · simp [show H=0 by omega,pairEnergy]

theorem critical_collision_windows {b : ℕ→ℕ}
    (short : Tendsto (fun p : ℕ => (b p:ℝ)/((p:ℝ)/log p)^(2/5:ℝ)) atTop (𝓝 0)) :
    ∃ τ : ℕ→ℝ,Antitone τ ∧ (∀ p,0<τ p) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun X => primeFraction X (fun p =>
        CollisionAccurate p (b p) (τ p) ∧ Accurate p (b p) (τ p) ∧ ∀ H≤b p,
          worstRelativeLoss p H≤(1+H*τ p)/(H+1))) atTop (𝓝 1) := by
  let f (p : ℕ) := maximalEnergy p (b p)
  let g (p : ℕ) := min 1 (f p)
  have gn (p : ℕ) : 0≤g p := le_min zero_le_one (energy_nonneg ..)
  have conv : Tendsto (fun X => primeMean X g) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => mean_nonneg (fun p _ => gn p)) _ (critical_energy_mean short)
    intro X
    exact div_le_div_of_nonneg_right (sum_le_sum (fun p _ => min_le_right 1 (f p))) (Nat.cast_nonneg _)
  obtain ⟨τ,anti,pos,lim,full⟩ := ordinary_good_set g gn (fun p => min_le_left 1 (f p)) conv
  refine ⟨τ,anti,pos,lim,eventual_prime_fraction full ?_⟩
  filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1)] with p small
  intro _ good
  have upper : maximalEnergy p (b p)≤τ p := (min_le_iff.mp good).resolve_left (not_le_of_gt small)
  have accurate := (accurate_iff (pos p).le).mpr ((loss_le_collision_max p (b p)).trans upper)
  exact ⟨(collision_accurate_iff (pos p).le).mpr upper,accurate,fun _ h => accurate_worst (pos p).le accurate h⟩

#print axioms CollisionAccurate
#print axioms collision_accurate_iff
#print axioms critical_collision_windows
end
end Erdos478.MaximalWindows