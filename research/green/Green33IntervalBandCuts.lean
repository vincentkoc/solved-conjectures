import Green33ArmSizePalette
import Green33UnrestrictedIntervalArms

/-! The common size classes separate near-interval pairs formed by two small parts. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N:ℕ} [NeZero N] {ι:Type*} [DecidableEq ι]

def anyInterval (A:Finset (ZMod N)) (label:ZMod N→ι) (i j:ι) : Prop :=
  ∃ L,nearCell (arm A label i) (arm A label j) L

def armClass (A:Finset (ZMod N)) (label:ZMod N→ι) (i:ι) : SizeClasses A.card :=
  classOf A.card (arm A label i).card (card_le_card (filter_subset ..))

theorem small_band_cuts (A:Finset (ZMod N)) (label:ZMod N→ι) (critical:A.card^2≤3*N) :
    ∃ bit:SizeClasses A.card→ι→Bool,∀ i j, i∉largeParts A label→j∉largeParts A label→
      armClass A label i=armClass A label j→anyInterval A label i j→
      bit (armClass A label i) i≠bit (armClass A label i) j := by
  classical
  let W:=arm A label
  let band:=armClass A label
  have ratio (i j:ι) (same:band i=band j) (hi:0<(W i).card) (hj:0<(W j).card) :
      1000*(W i).card≤1001*(W j).card := class_ratio same hi hj
  choose side cut using fun b=>band_separator W band b ratio
  refine ⟨fun b i=>decide (side b i),?_⟩
  rintro i j si sj same ⟨L,edge⟩
  have h₁ : 256*(W i).card≤A.card := Nat.le_of_not_gt (fun h=>si ((large_iff A label i).mpr h))
  have h₂ : 256*(W j).card≤A.card := Nat.le_of_not_gt (fun h=>sj ((large_iff A label j).mpr h))
  have cross:=cut (band i) i j rfl same.symm ⟨L,small_cell edge critical h₁ h₂⟩
  change decide (side (band i) i)≠decide (side (band i) j)
  by_cases h:side (band i) i
  · simp [h,cross.mp h]
  · have jpos : side (band i) j := by by_contra neg;exact h (cross.mpr neg)
    simp [h,jpos]


#print axioms small_band_cuts
end Green33GeometricCells
