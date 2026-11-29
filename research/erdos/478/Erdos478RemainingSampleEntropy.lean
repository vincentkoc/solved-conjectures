import Erdos478SamplePhaseInformation

/-! # Uncertainty in a uniform index after observing its class -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section
variable {X Z : Type*} [DecidableEq Z]

def remaining (I : Finset X) (hI : I.Nonempty) (s : X → Z) :=
  ((uniform I hI).imageLaw s).mean (fun z => (partLaw I hI s z).sourceEntropy)

theorem uniform_chain (I : Finset X) (hI : I.Nonempty) (s : X → Z) :
    remaining I hI s+(uniform I hI).entropy s=log I.card := by
  rw [remaining,Law.image_mean,Law.entropy,←Law.mean_add,←(uniform I hI).mean_const (log I.card)]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  have hz : s x∈I.image s := mem_image_of_mem s hx
  change (partLaw I hI s (s x)).sourceEntropy + (uniform I hI).info s x = log I.card
  rw [partLaw_eq hI hz,uniform_source,Law.info,uniform_mass,log_div]
  · change log ((part I s (s x)).card:ℝ)+ -(log ((part I s (s x)).card:ℝ)-log I.card)=_
    ring
  · exact_mod_cast (card_pos.mpr (part_nonempty hz)).ne'
  · exact_mod_cast (card_pos.mpr hI).ne'

theorem remaining_lower (I : Finset X) (hI : I.Nonempty) (s : X → Z) {m : ℕ}
    (cap : (I.image s).card≤m) : log ((I.card:ℝ)/m)≤remaining I hI s := by
  have pm : (0:ℝ)<m := by exact_mod_cast (card_pos.mpr (hI.image s)).trans_le cap
  have pi : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
  have mass : ∑ _z∈I.image s, (m:ℝ)⁻¹≤1 := by
    simp only [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
    exact (div_le_one pm).mpr (by exact_mod_cast cap)
  have cross := (uniform I hI).observable_cross_entropy s (fun _ => (m:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr pm) mass
  rw [Law.mean_const,log_inv,neg_neg] at cross
  rw [log_div pi.ne' pm.ne']
  linarith only [uniform_chain I hI s,cross]

#print axioms remaining_lower
end
end Erdos478.WeightedInformation
