import Erdos722MarkedPairSizeBias

/-! Contacts with a homogeneous family of marked pairs, counting each pair with its multiplicity
even when different pairs have the same union. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section

variable {X I : Type*} [DecidableEq X]

def markedContacts (P : Finset I) (points : I → Finset X) (U : Finset X) :=
  P.filter fun z => ¬Disjoint (points z) U

def markedDegree (P : Finset I) (points : I → Finset X) (x : X) :=
  (P.filter fun z => x∈points z).card

theorem contact_cover (P : Finset I) (points : I → Finset X) (U : Finset X) :
    (markedContacts P points U).card≤∑ x∈U,markedDegree P points x := by
  classical
  have sub : markedContacts P points U⊆U.biUnion (fun x => P.filter fun z => x∈points z) := by
    intro z h
    obtain ⟨hz,hit⟩ := mem_filter.mp h
    obtain ⟨x,h⟩ := not_disjoint_iff_nonempty_inter.mp hit
    exact mem_biUnion.mpr ⟨x,(mem_inter.mp h).2,mem_filter.mpr ⟨hz,(mem_inter.mp h).1⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

variable [Fintype X]

theorem total_marked_degree (P : Finset I) (points : I → Finset X) :
    ∑ x : X,markedDegree P points x=∑ z∈P,(points z).card := by
  classical
  simp only [markedDegree,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←card_filter]
  simp

theorem homogeneous_marked_contacts (P : Finset I) (points : I → Finset X) (U : Finset X)
    (hom : ∀ x y,markedDegree P points x=markedDegree P points y) :
    Fintype.card X*(markedContacts P points U).card≤U.card*(∑ z∈P,(points z).card) := by
  classical
  have vx (x : X) : Fintype.card X*markedDegree P points x=∑ z∈P,(points z).card := by
    rw [←total_marked_degree,show (∑ y : X,markedDegree P points y)=∑ _y : X,markedDegree P points x from
      sum_congr rfl (fun y _ => hom y x)]
    simp
  calc
    _≤Fintype.card X*(∑ x∈U,markedDegree P points x) := Nat.mul_le_mul_left _ (contact_cover ..)
    _=∑ _x∈U,∑ z∈P,(points z).card := by rw [mul_sum];exact sum_congr rfl (fun x _ => vx x)
    _=_ := by simp

omit [Fintype X] in
/-- For a transitive family it suffices to transport each marked index while relabelling points. -/
theorem degree_transport {P : Finset I} {points : I → Finset X} {x y : X}
    (e : Perm I) (g : Perm X) (xy : g x=y) (family : ∀ z,z∈P ↔ e z∈P)
    (compat : ∀ z∈P,(points z).map g.toEmbedding=points (e z)) :
    markedDegree P points x=markedDegree P points y := by
  classical
  apply card_nbij' e e.symm
  · intro z hz
    obtain ⟨h,m⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(family z).mp h,by rw [←compat z h,←xy];exact mem_map.mpr ⟨x,m,rfl⟩⟩
  · intro z hz
    obtain ⟨h,m⟩ := mem_filter.mp hz
    have back : e.symm z∈P := (family _).mpr (by simpa using h)
    have map := compat _ back
    rw [apply_symm_apply] at map
    rw [←map,←xy] at m
    exact mem_filter.mpr ⟨back,by simpa only [mem_map_equiv,symm_apply_apply] using m⟩
  · intro z _
    exact symm_apply_apply ..
  · intro z _
    exact apply_symm_apply ..

#print axioms markedContacts
#print axioms markedDegree
#print axioms contact_cover
#print axioms total_marked_degree
#print axioms homogeneous_marked_contacts
#print axioms degree_transport
end
end Erdos722.OddRegularPoisson
