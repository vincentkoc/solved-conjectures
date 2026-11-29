import Green33ReflectionIncidences
import Green33TranslateOverlap

/-! Nonzero translate overlaps bound intersections of distinct reflected parts. -/
namespace Green33PolynomialReflection
open Finset Green33ReflectionRigidity Green33TranslateOverlap Green33TailEnergy Green33Multiplicity
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A finite intersection cap expressed using ordinary unordered-pair excess. -/
def intersectionCap (A : Finset G) := 1 + Nat.sqrt (4 * sumExcess A)

theorem pair_overlap (A : Finset G) {s t : G} (ne : s≠t) :
    (reflectedPart A s∩reflectedPart A t).card ≤ intersectionCap A := by
  have inj : (reflectedPart A s∩reflectedPart A t).card≤(starts A (t-s)).card := by
    apply card_le_card_of_injOn (fun x => s-x)
    · intro x hx
      obtain ⟨hs,ht⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hs).2,by
        rw [show s-x+(t-s)=t-x by abel]; exact (mem_filter.mp ht).2⟩
    · intro x _ y _ eq
      exact sub_right_injective eq
  have b := translate_bound A (sub_ne_zero.mpr ne.symm)
  have sq : ((starts A (t-s)).card-1)^2≤4*sumExcess A :=
    (by simpa only [pow_two] using
      Nat.mul_le_mul_right ((starts A (t-s)).card-1) (Nat.sub_le (starts A (t-s)).card 1) :
      ((starts A (t-s)).card-1)^2≤(starts A (t-s)).card*((starts A (t-s)).card-1)).trans b
  have rt := Nat.le_sqrt'.mpr sq
  dsimp only [intersectionCap]
  omega

theorem reflection_incidence (A C : Finset G) :
    (∑ s∈C,reps A s)^2≤A.card*((∑ s∈C,reps A s)+C.card^2*intersectionCap A) := by
  simpa only [card_reflectedPart] using
    incidence_sq A C (reflectedPart A) (intersectionCap A) (fun _ _ => filter_subset ..)
      (fun _ _ _ _ ne => pair_overlap A ne)

#print axioms pair_overlap
#print axioms reflection_incidence
end Green33PolynomialReflection
