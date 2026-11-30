import Erdos722TripleSubpartitionCounts
import Erdos722ClosedPunctureSpectrum
import Erdos722SinglePunctureWitness

/-! Two complete induced punctures characterize the full induced projective
overlarge subpartitions, with the exact order spectrum and triple counts. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

/-- Only two distinct, prescribed fibers need to be tested with the upstream
Steiner incidence predicate on their actual induced points. -/
theorem induced_punctures_iff {U : Finset (OnePoint K)} (size : 3≤U.card) {t s : OnePoint K}
    (ht : t∈U) (hs : s∈U) (ne : t≠s) :
    (induced U t).IsBlockDesign 3 4 ∧ (induced U s).IsBlockDesign 3 4 ↔ isSubfieldLine U := by
  rw [induced_iff_closed,induced_iff_closed,two_hole_criterion size ht hs ne]

theorem induced_partition {U : Finset (OnePoint K)} (size : 3≤U.card) {t s : OnePoint K}
    (ht : t∈U) (hs : s∈U) (ne : t≠s) (first : (induced U t).IsBlockDesign 3 4)
    (second : (induced U s).IsBlockDesign 3 4) :
    (∀ u∈U,(induced U u).IsBlockDesign 3 4) ∧
      ∀ B⊆U,B.card=4 → ∃! u,u∈U ∧ centered u B := by
  have line := (induced_punctures_iff size ht hs ne).mp ⟨first,second⟩
  refine ⟨fun u hu ↦ (induced_iff_closed U u).mpr (subfieldLine_closed line hu),?_⟩
  intro B inc four
  obtain ⟨u,hu,hc,only⟩ := subline_center line inc four
  exact ⟨u,⟨hu,hc⟩,fun v hv ↦ only v hv.2⟩

/-- Over a binary field of prime extension degree on a subset of at least
four points, completeness at two holes forces the full ambient point set. -/
theorem prime_two_punctures {d : ℕ} (prime : d.Prime) (order : Nat.card K=2^d)
    {U : Finset (OnePoint K)} (size : 4≤U.card) {t s : OnePoint K}
    (ht : t∈U) (hs : s∈U) (ne : t≠s) (first : (induced U t).IsBlockDesign 3 4)
    (second : (induced U s).IsBlockDesign 3 4) : U=univ := by
  have line := (induced_punctures_iff (show 3≤U.card by omega) ht hs ne).mp ⟨first,second⟩
  exact (prime_exponent prime order line).resolve_left (by omega)

theorem exact_induced_orders {d n : ℕ} (order : Nat.card K=2^d) (hn : 3≤n) :
    (subpartitions K n).Nonempty ↔ ∃ e : ℕ, 0<e ∧ e∣d ∧ n=2^e+1 := by
  rw [←order_spectrum order]
  exact exists_congr fun U ↦ mem_subpartitions n hn U

#print axioms induced_punctures_iff
#print axioms induced_partition
#print axioms prime_two_punctures
#print axioms exact_induced_orders
end Erdos722.TwoPunctures
