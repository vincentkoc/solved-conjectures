import Erdos478InterpolatedAnchorWindows
import Erdos478RationalGridWindows

/-! Ordinary square-root-scale laws for the factorial-remainder map of Erdős 478. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology PrimeSpacing MaximalWindows WindowAverage
open scoped Classical
noncomputable section

def worstDeficit (p H T Q : ℕ) : ℕ := ((Ico 1 (p-H)).filter fun a => HasAnchor p a H T Q).sup
  fun a => H+1-((Icc a (a+H)).image (fun n => n.factorial%p)).card

theorem worst_relative_deficit {p T Q : ℕ} {e : ℝ} (nn : 0≤e) (ok : AccurateAnchors p T Q e)
    (H : ℕ) : (worstDeficit p H T Q:ℝ)/((H:ℝ)+1)≤e*H/((H:ℝ)+1) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound : worstDeficit p H T Q≤⌊e*H⌋₊ := by
    apply Finset.sup_le
    intro a ha
    obtain ⟨mem,lift⟩ := mem_filter.mp ha
    obtain ⟨pos,top⟩ := mem_Ico.mp mem
    have g := (ok a H pos (by omega) lift).1
    exact Nat.le_floor ((Nat.cast_le.mpr (loss_le_energy p a H)).trans g)
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (mul_nonneg nn (Nat.cast_nonneg H)))

theorem fixed_anchors {T : ℕ→ℕ} (q : ℕ)
    (short : Tendsto (fun p : ℕ => (T p:ℝ)/sqrt ((p:ℝ)/log p))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) q)) atTop (𝓝 0) ∧
      DensityGuarantee T (fun _ => q) :=
  ⟨bounded_denominator_mean q short,density_of_mean (bounded_denominator_mean q short)⟩

theorem unrestricted_anchors {T : ℕ→ℕ}
    (short : Tendsto (fun p : ℕ => (T p:ℝ)/(sqrt p/log p))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) (T p))) atTop (𝓝 0) ∧
      DensityGuarantee T T :=
  ⟨all_denominators_mean short,density_of_mean (all_denominators_mean short)⟩

theorem two_ended_windows {T : ℕ→ℕ}
    (short : Tendsto (fun p : ℕ => (T p:ℝ)/sqrt ((p:ℝ)/log p))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    ∃ τ : ℕ→ℝ,Antitone τ ∧ (∀ p,0<τ p) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun X => primeFraction X (fun p => ∀ a H : ℕ,0<a → a+H<p → H≤T p →
        (a+H≤2*T p ∨ p≤a+2*T p) → WindowGuarantee p a H (τ p))) atTop (𝓝 1) := by
  obtain ⟨τ,anti,pos,lim,good⟩ := (fixed_anchors 1 short).2
  refine ⟨τ,anti,pos,lim,eventual_prime_fraction good ?_⟩
  exact Eventually.of_forall fun p _ all a H ha ep height ends => all a H ha ep (endpoint_anchor ep height ends)

#print axioms worstDeficit
#print axioms worst_relative_deficit
#print axioms fixed_anchors
#print axioms unrestricted_anchors
#print axioms two_ended_windows
end
end Erdos478.AnchoredMass
