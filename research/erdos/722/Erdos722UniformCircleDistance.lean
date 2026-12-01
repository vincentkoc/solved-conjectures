import Erdos722AdversarialCircleErasures
import Erdos722SharpCircleTestBudgets
import Erdos722ChangedEmbeddingCircles

/-! An integral erasure allowance growing with q, and a concrete
two-sided failure count with the source's Steiner predicate. -/
namespace Erdos722.CircleTestDistance
open Finset Matrix OnePoint ErasedDirections OffPencil SublinePencils QuadraticCircleRigidity
open scoped Classical

theorem quarter_room {q : ℕ} (large : 4≤q) : (q/4-1)*(2*q+4)^2<q*(q^2+1) := by
  have h := Nat.div_mul_le_self q 4
  have pos : 0<q/4 := Nat.div_pos large (by decide)
  have room : 4*(q/4-1)+4≤q := by omega
  nlinarith [Nat.mul_le_mul_right ((q+2)^2) room]

variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E : Subfield K) [Fintype E]

theorem circle_distance_range (q : ℕ) (order : Fintype.card E=q) (large : 2<q) (square : Fintype.card K=q^2) :
    (design E).IsBlockDesign 3 (q+1) ∧ (design E).card=q*(q^2+1) ∧
      (∀ u : Equiv.Perm (OnePoint K),(failed E E u.toEmbedding).Nonempty →
        q*(q^2+1)≤(2*q+4)*(failed E E u.toEmbedding).card) ∧
      ∀ x y : OnePoint K,x≠y → (failed E E (Equiv.swap x y).toEmbedding).card=2*(q^2-1) := by
  obtain ⟨st,bc,_⟩ := prescribed_circle_tests.{0} E q order large square ∞
  have points := Fintype.card_option (α:=K)
  rw [square] at points
  exact ⟨st,bc,fun u bad ↦ quadratic_failure_bound E E q order large square u.toEmbedding bad,
    fun _ _ ne ↦ swap_failure_count st large points ne⟩

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.quarter_room
#print axioms Erdos722.CircleTestDistance.circle_distance_range
