import Erdos478WeightedCellCoding
import Erdos478ProbabilityLevelSizes
import Erdos478TripleFrequencyCells

/-! # Turning a three-observable box estimate into pointwise information -/
namespace Erdos478.WeightedInformation.Law
open Finset Real
noncomputable section
variable {X Y : Type*} [DecidableEq Y] (P : Law X) (f g h : X → Y)

/-- The restricted box estimate needed for the three observables on this support. -/
def BoxBound : Prop := ∀ (J : Finset X),J⊆P.support → ∀ (A B C : Finset Y),
  (∀ x∈J,f x∈A ∧ g x∈B ∧ h x∈C) → J.card^6≤1331*A.card^3*B.card^4*C.card^4

def labelOf (x : X) : Label := (P.level f (f x),P.level g (g x),P.level h (h x))

theorem weighted_log_cell (box : P.BoxBound f g h) {x : X} (hx : x∈P.support) :
    6*log (P.cell (P.labelOf f g h) (P.labelOf f g h x)).card ≤
      log 1331+11+3*P.info f x+4*P.info g x+4*P.info h x := by
  let J := P.cell (P.labelOf f g h) (P.labelOf f g h x)
  let A := P.bin f (P.level f (f x))
  let B := P.bin g (P.level g (g x))
  let C := P.bin h (P.level h (h x))
  have hit (u : X) (hu : u∈J) : f u∈A ∧ g u∈B ∧ h u∈C := by
    obtain ⟨hs,eq⟩ := mem_filter.mp hu
    change P.labelOf f g h u=P.labelOf f g h x at eq
    have e := Prod.ext_iff.mp eq
    have e' := Prod.ext_iff.mp e.2
    exact ⟨mem_filter.mpr ⟨mem_image_of_mem f hs,e.1⟩,
      mem_filter.mpr ⟨mem_image_of_mem g hs,e'.1⟩,
      mem_filter.mpr ⟨mem_image_of_mem h hs,e'.2⟩⟩
  have cp : 0<J.card := P.cell_pos _ hx
  have l := SampleEntropy.log_box cp (card_pos.mpr ⟨_,P.observed_mem f hx⟩)
    (card_pos.mpr ⟨_,P.observed_mem g hx⟩) (card_pos.mpr ⟨_,P.observed_mem h hx⟩)
    (box J (filter_subset ..) A B C hit)
  change 6*log J.card≤_
  linarith only [l,P.log_bin f hx,P.log_bin g hx,P.log_bin h hx]

theorem mean_label :
    P.mean (fun x => levelSum (P.labelOf f g h x))≤3*P.sourceEntropy := by
  have per (x : X) (hx : x∈P.support) : levelSum (P.labelOf f g h x)≤P.info f x+P.info g x+P.info h x :=
    add_le_add (add_le_add (P.level_le f hx) (P.level_le g hx)) (P.level_le h hx)
  have v := P.mean_mono per
  rw [P.mean_add,P.mean_add] at v
  change _≤P.entropy f+P.entropy g+P.entropy h at v
  linarith only [v,P.entropy_le_source f,P.entropy_le_source g,P.entropy_le_source h]

theorem mean_log_cell (box : P.BoxBound f g h) :
    6*P.mean (fun x => log (P.cell (P.labelOf f g h) (P.labelOf f g h x)).card)≤
      log 1331+11+3*P.entropy f+4*P.entropy g+4*P.entropy h := by
  have v := P.mean_mono (fun _ hx => P.weighted_log_cell f g h box hx)
  simp only [mean_add,mean_smul,mean_const,entropy] at v ⊢
  exact v

#print axioms mean_log_cell
end
end Erdos478.WeightedInformation.Law
