import Erdos722CriticalDirectionIncidences
import Erdos722CriticalDirectionCharges

/-! One relabelling simultaneously avoids every prescribed direction in a list
of fixed-point-free permutations whose length is linear in the order. -/
namespace Erdos722.CriticalDirections
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def directionCost (r : ℕ) :=
  8*(4*r)*(r+1)*incidenceFactor r*binomialFactor (4*r)

def orderFloor (r : ℕ) := max (8*r) (3*binomialFactor (4*r))

theorem directionCost_pos {r : ℕ} (hr : 1≤r) : 0<directionCost r := by
  have f := binomialFactor_pos (4*r)
  unfold directionCost incidenceFactor
  positivity

theorem simultaneous_direction_avoidance {r : ℕ} (hr : 1≤r) (D : Finset (Finset X))
    (u : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (S : Finset (Perm X)) (free : ∀ s∈S,∀ x,s x≠x)
    (large : orderFloor r≤Fintype.card X) (room : S.card*directionCost r≤Fintype.card X) :
    ∃ g : Perm X,∀ s∈S,∀ A∈D,∀ B∈D,
      (A.map g.toEmbedding).map s.toEmbedding ≠ B.map g.toEmbedding := by
  obtain ⟨v₁,v₂⟩ := max_le_iff.mp large
  have budget : 8*(4*r)*Fintype.card (Option (Fin r))*(S.card*incidenceFactor r)*
      binomialFactor (4*r)≤Fintype.card X := by
    simpa only [directionCost,Fintype.card_option,Fintype.card_fin,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.mul_comm] using room
  obtain ⟨g,avoid⟩ := exists_avoiding_counted_rows (sourceRows r D) (destinationRows r S)
    (width r) (4*r) (S.card*incidenceFactor r) (width_bounds hr) (by omega) v₂ budget
    (source_width u) (destination_width r S) (source_incidence hr D u thin S free)
    (destination_incidence hr D u thin S free)
  refine ⟨g,?_⟩
  intro s hs A ha B hb eqv
  by_cases same : A=B
  · subst B
    apply avoid none A ha (A.map g.toEmbedding)
    · apply mem_biUnion.mpr
      exact ⟨s,hs,(stableBlocks_spec ..).mpr ⟨by rw [card_map,u A ha],eqv⟩⟩
    · rfl
  · let t : Fin r := ⟨(A∩B).card,thin A ha B hb same⟩
    have left : A∪B ∈ sourceRows r D (some t) :=
      mem_joinedRows.mpr ⟨A,ha,B,hb,by rw [inter_comm],rfl⟩
    have right : (A∪B).map g.toEmbedding ∈ destinationRows r S (some t) := by
      apply mem_biUnion.mpr
      refine ⟨s,hs,mem_unionTargets.mpr ⟨A.map g.toEmbedding,by rw [card_map,u A ha],?_,?_⟩⟩
      · rw [eqv,←map_inter,card_map]
      · rw [eqv,map_union]
    exact avoid (some t) (A∪B) left _ right rfl

#print axioms directionCost_pos
#print axioms simultaneous_direction_avoidance
end
end Erdos722.CriticalDirections
