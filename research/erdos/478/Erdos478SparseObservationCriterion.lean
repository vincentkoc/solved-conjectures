import Erdos478RandomFactorialReadCounts
import FormalConjectures.ErdosProblems.«478»

/-! The canonical deterministic prime limit is equivalent to convergence
in probability of a score computed from one sparse independent mask. -/
namespace Erdos478.ThinnedImages
open Finset Filter
open scoped Classical Topology

def observedConvergence (c : ℝ) : Prop :=
  ∀ ε : ℝ,0<ε → ∀ η : ℝ,0<η → ∀ᶠ p : ℕ in atTop ⊓ Filter.principal {n : ℕ | n.Prime},
    maskChance p (fun J ↦ ε≤|readout p J-c|)<η

theorem sparse_probability_iff (c : ℝ) :
    Tendsto (fun p : ℕ ↦ (((Ico 1 p).image (fun i ↦ i.factorial%p)).card:ℝ)/p)
      (atTop ⊓ Filter.principal {n : ℕ | n.Prime}) (𝓝 c) ↔ observedConvergence c := by
  let L := (atTop : Filter ℕ) ⊓ Filter.principal {n : ℕ | n.Prime}
  change Tendsto target L (𝓝 c) ↔ _
  have le : L≤atTop := inf_le_left
  have pos : ∀ᶠ p in L,1≤precision p := (precision_grows.eventually_ge_atTop 1).filter_mono le
  constructor
  · intro ends ε ep η et
    have near := (Metric.tendsto_nhds.mp ends) (ε/2) (half_pos ep)
    filter_upwards [near,(accurate (half_pos ep) et).filter_mono le,pos] with p close small hp
    have s0 : 0≤ sampleRate (precision p) := inv_nonneg.mpr (by positivity)
    have s1 : sampleRate (precision p)≤1 := (inv_le_one₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast hp)
    apply (chance_mono _ s0 s1 ?_).trans_lt small
    intro J _ fail
    rw [Real.dist_eq] at close
    have tri := abs_sub_le (readout p J) (target p) c
    linarith
  intro observed
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have a := observed (ε/2) (half_pos ep) (1/3) (by norm_num)
  have b := (accurate (half_pos ep) (by norm_num : (0:ℝ)<1/3)).filter_mono le
  filter_upwards [a,b,pos] with p near acc hp
  have s0 : 0≤ sampleRate (precision p) := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate (precision p)≤1 := (inv_le_one₀ (by exact_mod_cast hp)).mpr (by exact_mod_cast hp)
  let A (J : Finset ℕ) := ε/2≤|readout p J-c|
  let B (J : Finset ℕ) := ε/2≤|readout p J-target p|
  have bound := chance_or (window p) s0 s1 A B
  have sum : chance (window p) (sampleRate (precision p)) A+chance (window p) (sampleRate (precision p)) B<1 := by
    change maskChance p A+maskChance p B<1
    change maskChance p A<1/3 at near
    change maskChance p B<1/3 at acc
    linarith
  obtain ⟨J,_,ok⟩ := exists_outside _ _ _ (bound.trans_lt sum)
  have good := not_or.mp ok
  have v := lt_of_not_ge good.1
  have w := lt_of_not_ge good.2
  change |readout p J-c|<ε/2 at v
  change |readout p J-target p|<ε/2 at w
  rw [Real.dist_eq]
  have tri := abs_sub_le (target p) (readout p J) c
  rw [abs_sub_comm (target p) (readout p J)] at tri
  linarith

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.observedConvergence
#print axioms Erdos478.ThinnedImages.sparse_probability_iff
