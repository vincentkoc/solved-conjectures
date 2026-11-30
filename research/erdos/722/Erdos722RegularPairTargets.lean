import Erdos722HomogeneousPairContacts

/-! Uniform point degrees for marked disjoint pairs and their right-translate subfamily,
using left multiplication in a group of arbitrary finite order. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def pairPoints (s : Finset X × Finset X) := s.1∪s.2

def pairRelabel (g : Perm X) := g.finsetCongr.prodCongr g.finsetCongr

theorem map_pair_points (g : Perm X) (s : Finset X × Finset X) :
    (pairPoints s).map g.toEmbedding=pairPoints (pairRelabel g s) := map_union ..

variable [Fintype X]

def ambientPairs (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : Finset (Finset X × Finset X) :=
  univ.filter fun z => z.1.card=k ∧ z.2.card=k ∧ Disjoint z.1 z.2

theorem mem_ambientPairs {k : ℕ} {z : Finset X × Finset X} :
    z∈ambientPairs X k ↔ z.1.card=k ∧ z.2.card=k ∧ Disjoint z.1 z.2 := by simp [ambientPairs]

theorem ambient_preserved (g : Perm X) (k : ℕ) (z : Finset X × Finset X) :
    z∈ambientPairs X k ↔ pairRelabel g z∈ambientPairs X k := by
  simp only [mem_ambientPairs]
  change _ ↔ (z.1.map g.toEmbedding).card=k ∧ (z.2.map g.toEmbedding).card=k ∧
    Disjoint (z.1.map g.toEmbedding) (z.2.map g.toEmbedding)
  rw [card_map,card_map,disjoint_map]

theorem ambient_pair_contacts (U : Finset X) (k : ℕ) :
    Fintype.card X*(markedContacts (ambientPairs X k) pairPoints U).card≤
      U.card*((ambientPairs X k).card*(2*k)) := by
  have hom (x y : X) : markedDegree (ambientPairs X k) pairPoints x=markedDegree (ambientPairs X k) pairPoints y :=
    degree_transport (pairRelabel (Equiv.swap x y)) (Equiv.swap x y) (Equiv.swap_apply_left ..)
      (ambient_preserved _ k) (fun z _ => map_pair_points _ z)
  have size (z : Finset X × Finset X) (hz : z∈ambientPairs X k) : (pairPoints z).card=2*k := by
    obtain ⟨a,b,d⟩ := mem_ambientPairs.mp hz
    simp only [pairPoints,card_union_of_disjoint d,a,b,two_mul]
  simpa only [sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] using
    homogeneous_marked_contacts (ambientPairs X k) pairPoints U hom

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def regularPairTargets (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Finset (Finset G × Finset G) :=
  (ambientPairs G k).filter fun z => ∃ a : G,z.1.map (Equiv.mulRight a).toEmbedding=z.2

theorem regular_target_preserved (a : G) (k : ℕ) (z : Finset G × Finset G) :
    z∈regularPairTargets G k ↔ pairRelabel (Equiv.mulLeft a) z∈regularPairTargets G k := by
  let L := Equiv.mulLeft a
  have comm (S : Finset G) (b : G) : (S.map L.toEmbedding).map (Equiv.mulRight b).toEmbedding=
      (S.map (Equiv.mulRight b).toEmbedding).map L.toEmbedding := by
    rw [map_map,map_map]
    congr 1
    exact Function.Embedding.ext (fun x => mul_assoc ..)
  simp only [regularPairTargets,mem_filter]
  rw [←ambient_preserved L k z]
  apply and_congr_right
  intro _
  change (∃ b : G,z.1.map (Equiv.mulRight b).toEmbedding=z.2) ↔
    ∃ b : G,(z.1.map L.toEmbedding).map (Equiv.mulRight b).toEmbedding=z.2.map L.toEmbedding
  simp_rw [comm,map_inj]

theorem regular_pair_contacts (U : Finset G) (k : ℕ) :
    Fintype.card G*(markedContacts (regularPairTargets G k) pairPoints U).card≤
      U.card*((regularPairTargets G k).card*(2*k)) := by
  have hom (x y : G) : markedDegree (regularPairTargets G k) pairPoints x=markedDegree (regularPairTargets G k) pairPoints y := by
    let a := y*x⁻¹
    have xy : Equiv.mulLeft a x=y := by change (y*x⁻¹)*x=y;simp
    exact degree_transport (pairRelabel (Equiv.mulLeft a)) (Equiv.mulLeft a) xy
      (regular_target_preserved a k) (fun z _ => map_pair_points _ z)
  have size (z : Finset G × Finset G) (hz : z∈regularPairTargets G k) : (pairPoints z).card=2*k := by
    obtain ⟨a,b,d⟩ := mem_ambientPairs.mp (mem_filter.mp hz).1
    simp only [pairPoints,card_union_of_disjoint d,a,b,two_mul]
  simpa only [sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] using
    homogeneous_marked_contacts (regularPairTargets G k) pairPoints U hom

#print axioms pairPoints
#print axioms pairRelabel
#print axioms map_pair_points
#print axioms ambientPairs
#print axioms mem_ambientPairs
#print axioms ambient_preserved
#print axioms ambient_pair_contacts
#print axioms regularPairTargets
#print axioms regular_target_preserved
#print axioms regular_pair_contacts
end
end Erdos722.OddRegularPoisson
