import Erdos478FiniteWeightedInformation

/-! # Cross entropy for a finite observable on its image -/
namespace Erdos478.WeightedInformation.Law
open Finset Real
noncomputable section
variable {X Y : Type*} [DecidableEq Y] (P : Law X) (f : X → Y)

def imageLaw : Law Y where
  support := P.support.image f
  weight := P.mass f
  positive := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (P.positive _ hx).trans_le (P.mass_ge f hx)
  total := P.mass_total f

theorem image_mean (g : Y → ℝ) : (P.imageLaw f).mean g=P.mean (fun x => g (f x)) := by
  unfold mean imageLaw mass
  simp only [sum_mul]
  calc
    _ = ∑ y∈P.support.image f,∑ x∈P.support.filter (fun x => f x=y),P.weight x*g (f x) :=
      sum_congr rfl fun y _ => sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _

theorem observable_cross_entropy (q : Y → ℝ) (pos : ∀ y∈P.support.image f,0<q y)
    (total : ∑ y∈P.support.image f,q y≤1) : P.entropy f≤P.mean (fun x => -log (q (f x))) := by
  have e := (P.imageLaw f).subprobability_bound q pos total
  change (P.imageLaw f).mean (fun y => -log (P.mass f y))≤_ at e
  rw [P.image_mean,P.image_mean] at e
  exact e

#print axioms observable_cross_entropy
end
end Erdos478.WeightedInformation.Law
