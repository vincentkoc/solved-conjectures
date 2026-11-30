import Green51TupleAnchorAverages
import Green51PhysicalHyperplaneVariance

/-! # Exact sampling distance from the affine span of the missing labels -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FlatMultiplicityLaw
open scoped Classical Pointwise

theorem avoiding_complement {d : ℕ} (A : Finset (Cube d)) : avoiding (A+A)ᶜ=surviving A := by
  ext S
  simp only [avoiding,surviving,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    by_contra out
    exact Finset.disjoint_left.mp h (mem_compl.mpr out) hx
  · intro h
    exact Finset.disjoint_left.mpr fun x hx hx' => (mem_compl.mp hx) (h hx')

theorem physical_rank_average {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) (pos : 0< contained 1 A)
    {w : Cube (n+2)} (hw : w∉A+A) :
    distance (h+1) A = (∑ u : Fin h → Cube (n+2),(2:ℝ)^(Module.finrank (ZMod 2) (joined (A+A)ᶜ w u)))/
      (2:ℝ)^((n+2)*(h+1)) := by
  let D := (A+A)ᶜ
  have hit : w∈D := mem_compl.mpr hw
  have eq : avoiding D=surviving A := avoiding_complement A
  have room : 0<(avoiding D).card := eq ▸ pos
  letI : Nonempty ↥(avoiding D) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe] using room)
  have half (s : ↥(avoiding D)) : s.val.card=2*2^n := survivor_size A ⟨s.val,eq ▸ s.property⟩
  have size : Fintype.card (Cube (n+2))=2*(2*2^n) := by rw [space_size];ring
  have result := rank_average D hit room (unit_mean (h+1) _ _ half size)
  unfold distance
  rw [←eq]
  exact result

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.avoiding_complement
#print axioms Green51HiddenFlatSampling.physical_rank_average
