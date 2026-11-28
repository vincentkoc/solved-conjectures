import Green51ExactTwentyCount
import Green51OrbitSymmetries

/-! # Symmetry frequencies for uniformly sampled labelled extremizers -/

open Finset Green50Downsets Green51TwentyCodeModels Green51TwentyOrbitClassification
open Green51FrameExtension Green51TenDimensions
namespace Green51TwentyLabelCount
local notation "V" => Cube 12

theorem labelled_orbit (k : Fin 21) (hk : k∈surviving) :
    Nat.card {A : Finset V // SameOrbit (labelSet k) A} =
      26385458351250481733136055834218002085052416000 / orders k := by
  have pos := (show ∀ i∈surviving,orders i≠0 by decide +kernel) k hk
  have h := single k
  rw [orders_verified k hk] at h
  exact Nat.eq_div_of_mul_eq_right pos (by simpa only [Nat.mul_comm] using h)

def ofOrder (m : ℕ) := surviving.filter (fun k => orders k=m)

theorem frequency (m : ℕ) :
    Nat.card {A : Finset V // Extremal A ∧ symmetries A=m} =
      ∑ j : ↥(ofOrder m),26385458351250481733136055834218002085052416000 / orders j.val := by
  classical
  have data (j : ↥(ofOrder m)) : j.val∈surviving ∧ orders j.val=m := mem_filter.mp j.property
  calc
    _ = ∑ j : ↥(ofOrder m), Nat.card {A : Finset V // SameOrbit (labelSet j.val) A} := by
      apply Green51OrbitPartition.mass
      · intro j A rel
        refine ⟨⟨?_,preserves_avoidance rel ((avoids _).mpr (data j).1)⟩,?_⟩
        · obtain ⟨g,t,rfl⟩ := rel
          rw [card_image_of_injective _ (fun _ _ eq => g.injective (add_right_cancel eq))]
          simp [labelSet,card_image_of_injective _ (injective_site _)]
        · exact (same_symmetries rel).symm.trans ((orders_verified _ (data j).1).trans (data j).2)
      · rintro A ⟨⟨size,avoid⟩,groupSize⟩
        obtain ⟨j,rel,unique⟩ := (Green51EffectiveTwenty.classification A size).mp avoid
        have ord : orders j.val=m := (orders_verified _ j.property).symm.trans
          ((same_symmetries rel).symm.trans groupSize)
        refine ⟨⟨j.val,mem_filter.mpr ⟨j.property,ord⟩⟩,reverse_orbit rel,?_⟩
        intro i h
        exact Subtype.ext (congrArg (fun z : ↥surviving => z.val) (unique ⟨i.val,(data i).1⟩ (reverse_orbit h)))
    _ = _ := sum_congr rfl (fun j _ => labelled_orbit _ (data j).1)

/-- Exactly 108/163 of the labelled extremizers have eight affine symmetries. -/
theorem eight_share :
    163 * Nat.card {A : Finset V // Extremal A ∧ symmetries A=8} =
    108 * Nat.card {A : Finset V // Extremal A} := by
  rw [frequency,total]
  decide +kernel

end Green51TwentyLabelCount
#print axioms Green51TwentyLabelCount.labelled_orbit
#print axioms Green51TwentyLabelCount.frequency
#print axioms Green51TwentyLabelCount.eight_share
