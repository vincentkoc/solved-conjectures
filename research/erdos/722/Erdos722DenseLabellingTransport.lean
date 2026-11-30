import Erdos722DenseLabelledCollisionCount
import Erdos722RegularLabellingCensus

/-! Transport the collision histogram from permutations of a group to actual
bijections from the point set of the prescribed design. -/

namespace Erdos722.DenseRegularCollisions
open Finset Equiv OddRegularPoisson BlockRefinements
open scoped Classical
noncomputable section
variable {X G : Type*} [Fintype X] [DecidableEq X] [Group G] [Fintype G] [DecidableEq G]

omit [Fintype X] in
theorem transport_collision_count (D : Finset (Finset X)) (k : ℕ) (w : X≃G) (g : Perm G) :
    labelledCollisionCount D k (w.trans g) = labelledCollisionCount (transport w.toEmbedding D) k g := by
  let L := w.finsetCongr.prodCongr w.finsetCongr
  have mem (A : Finset X) : A.map w.toEmbedding∈transport w.toEmbedding D ↔ A∈D := by
    rw [mem_transport]
    constructor
    · rintro ⟨B,h,e⟩
      exact (map_inj.mp e) ▸ h
    · exact fun h => ⟨A,h,rfl⟩
  have eq : (orderedLabelledMatches D k (w.trans g)).map L.toEmbedding =
      orderedLabelledMatches (transport w.toEmbedding D) k g := by
    ext y
    obtain ⟨z,rfl⟩ := L.surjective y
    rw [mem_map_equiv,L.symm_apply_apply]
    simp only [orderedLabelledMatches,orderedDisjoint,mem_filter,mem_product]
    change ((z.1∈D ∧ z.2∈D) ∧ Disjoint z.1 z.2) ∧ _ ↔
      ((z.1.map w.toEmbedding∈transport w.toEmbedding D ∧ z.2.map w.toEmbedding∈transport w.toEmbedding D) ∧
        Disjoint (z.1.map w.toEmbedding) (z.2.map w.toEmbedding)) ∧
        ((z.1.map w.toEmbedding).map g.toEmbedding,(z.2.map w.toEmbedding).map g.toEmbedding)∈_
    simp only [mem,disjoint_map,map_map]
    rfl
  unfold labelledCollisionCount
  rw [←eq,card_map]

def labellingException (D : Finset (Finset X)) (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (r k : ℕ) (c η : ℝ) :=
  (((univ.filter fun e : X≃G =>
    η≤|(labelledCollisionCount D k e:ℝ)/(Fintype.card G:ℝ)^(denseDegree r k)-c|).card:ℝ)/
      (Fintype.card G).factorial)

theorem labelling_exception_eq (D : Finset (Finset X)) (w : X≃G) {r k : ℕ} (kp : 0<k)
    (uniform : ∀ A∈transport w.toEmbedding D, A.card=k) (c η : ℝ) :
    labellingException D G r k c η = exceptionalFraction (scaledCount (transport w.toEmbedding D) r k) c η := by
  let B := transport w.toEmbedding D
  let L : Perm G ≃ (X≃G) :=
    ⟨fun g => w.trans g, fun e => w.symm.trans e, (by intro g;ext x;simp), (by intro e;ext x;simp)⟩
  let F := univ.filter fun g : Perm G => η≤|scaledCount B r k g-c|
  let E := univ.filter fun e : X≃G => η≤|(labelledCollisionCount D k e:ℝ)/(Fintype.card G:ℝ)^(denseDegree r k)-c|
  have eq : F.map L.toEmbedding=E := by
    ext e
    obtain ⟨g,rfl⟩ := L.surjective e
    rw [mem_map_equiv,L.symm_apply_apply]
    change g∈F ↔ w.trans g∈E
    simp only [F,E,mem_filter,mem_univ,true_and]
    rw [transport_collision_count D k w g, actual_marked_count _ kp uniform g]
    rfl
  change (E.card:ℝ)/(Fintype.card G).factorial = (F.card:ℝ)/(Fintype.card (Perm G):ℝ)
  rw [←eq,card_map,Fintype.card_perm]

#print axioms transport_collision_count
#print axioms labellingException
#print axioms labelling_exception_eq
end
end Erdos722.DenseRegularCollisions
