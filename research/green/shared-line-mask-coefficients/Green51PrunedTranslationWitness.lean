import Green51TwoCoordinateSlices

/-! # Preserving a witness when adjoining a translated repair -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

noncomputable def trimmed (D A P : Finset V) (g : V) : Finset V :=
  P.filter fun u => (∀ v ∈ P,u+v ∉ D) ∧ (∀ a ∈ A,u+g+a ∉ D)

noncomputable def extend (D A P : Finset V) (g : V) : Finset V :=
  A ∪ (trimmed D A P g).image (fun u => u+g)

theorem safe_extension (two : ∀ x : V,x+x=0) (D A P : Finset V) (g : V)
    (safe : Disjoint (A+A) D) :
    A ⊆ extend D A P g ∧ (extend D A P g).card ≤ A.card+P.card ∧
      Disjoint (extend D A P g+extend D A P g) D := by
  refine ⟨subset_union_left,(card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (card_le_card (filter_subset _ _))) _),?_⟩
  apply disjoint_left.mpr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  rcases mem_union.mp ha with wa|na <;> rcases mem_union.mp hb with wb|nb
  · exact disjoint_left.mp safe (add_mem_add wa wb)
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp nb
    simpa only [add_comm a (u+g)] using (mem_filter.mp hu).2.2 a wa
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp na
    exact (mem_filter.mp hu).2.2 b wb
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp na
    obtain ⟨v,hv,rfl⟩ := mem_image.mp nb
    rw [add_add_add_comm u g v g,two,add_zero]
    exact (mem_filter.mp hu).2.1 v (mem_filter.mp hv).1

def externalMoves (D A : Finset V) (a b : V) :=
  ((D+A).image fun x => x-a) ∪ ((D+A).image fun x => x-b)

theorem external_budget (D A : Finset V) (a b : V) :
    (externalMoves D A a b).card ≤ 2*D.card*A.card := by
  have l : ((D+A).image fun x => x-a).card ≤ D.card*A.card := card_image_le.trans card_add_le
  have r : ((D+A).image fun x => x-b).card ≤ D.card*A.card := card_image_le.trans card_add_le
  exact (card_union_le _ _).trans (by rw [Nat.mul_assoc];omega)

theorem keep_witness (two : ∀ x : V,x+x=0) (D A P : Finset V) {a b g : V}
    (ha : a ∈ P) (hb : b ∈ P) (okA : ∀ x ∈ P,a+x ∉ D) (okB : ∀ x ∈ P,b+x ∉ D)
    (outside : g ∉ externalMoves D A a b) :
    a+b ∈ extend D A P g+extend D A P g := by
  have cross {u v : V} (hv : v ∈ A) (h : u+g+v ∈ D) : u+g ∈ D+A := by
    have hit := add_mem_add h hv
    rwa [add_assoc (u+g),two,add_zero] at hit
  have la : a ∈ trimmed D A P g := by
    apply mem_filter.mpr
    refine ⟨ha,okA,fun v hv h => ?_⟩
    exact outside (mem_union_left _ (mem_image.mpr ⟨_,cross hv h,by abel⟩))
  have lb : b ∈ trimmed D A P g := by
    apply mem_filter.mpr
    refine ⟨hb,okB,fun v hv h => ?_⟩
    exact outside (mem_union_right _ (mem_image.mpr ⟨_,cross hv h,by abel⟩))
  exact mem_add.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ la),_,
    mem_union_right _ (mem_image_of_mem _ lb),by rw [add_add_add_comm,two,add_zero]⟩

end Green51SharedLines

#print axioms Green51SharedLines.safe_extension
#print axioms Green51SharedLines.external_budget
#print axioms Green51SharedLines.keep_witness
