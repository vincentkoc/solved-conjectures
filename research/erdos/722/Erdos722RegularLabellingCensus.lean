import Erdos722RegularPackingProbability
import Erdos722HigherRankPrescribedGroups

/-! Count the actual bijections from the prescribed point set to the group that separate every pair of translates. -/
namespace Erdos722.RegularPoisson
open Finset Equiv RegularPacking BlockRefinements CyclicPacking HigherRegularPacking
open scoped Classical
noncomputable section
variable {X G : Type*} [Fintype X] [Group G] [Fintype G]

def packingLabellings (D : Finset (Finset X)) (G : Type*) [Group G] [Fintype G] : Finset (X ≃ G) :=
  univ.filter fun e => ∀ a b : G,a≠b → Disjoint (regularCopy D e a) (regularCopy D e b)

omit [Fintype X] [Fintype G] in
private theorem shift_compose (A : Finset G) (a b : G) :
    (A.map (Equiv.mulRight a).toEmbedding).map (Equiv.mulRight b).toEmbedding =
      A.map (Equiv.mulRight (a*b)).toEmbedding := by
  rw [map_map]
  congr 1
  ext x
  exact mul_assoc x a b

theorem packing_label_iff (D : Finset (Finset X)) (w : X ≃ G) (f : Perm G) :
    w.trans f∈packingLabellings D G ↔ f∈successfulLabels (transport w.toEmbedding D) := by
  let e := w.trans f
  have one (A : Finset G) : A.map (Equiv.mulRight (1:G)).toEmbedding=A := by
    have eq : (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G := by ext x;simp
    rw [eq,map_refl]
  have row (A : Finset X) : (A.map w.toEmbedding).map f.toEmbedding=A.map e.toEmbedding := map_map ..
  constructor
  · intro h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    obtain ⟨g,ng,A,a,B,b,hit⟩ := (mem_filter.mp bad).2
    obtain ⟨P,p,rfl⟩ := mem_transport.mp a
    obtain ⟨Q,q,rfl⟩ := mem_transport.mp b
    unfold translateMatch at hit
    rw [row,row] at hit
    have u : Q.map e.toEmbedding∈regularCopy D e g := mem_regularCopy.mpr ⟨P,p,hit⟩
    have v : Q.map e.toEmbedding∈regularCopy D e 1 := mem_regularCopy.mpr ⟨Q,q,one _⟩
    exact disjoint_left.mp ((mem_filter.mp h).2 g 1 ng) u v
  · intro good
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro a b ne
    apply disjoint_left.mpr
    intro C ca cb
    obtain ⟨P,p,pa⟩ := mem_regularCopy.mp ca
    obtain ⟨Q,q,qb⟩ := mem_regularCopy.mp cb
    have same := congrArg (fun U : Finset G => U.map (Equiv.mulRight b⁻¹).toEmbedding) (pa.trans qb.symm)
    rw [shift_compose,shift_compose,mul_inv_cancel,one] at same
    have hit : translateMatch (P.map w.toEmbedding) (Q.map w.toEmbedding) (Equiv.mulRight (a*b⁻¹)) f := by
      unfold translateMatch;rw [row,row];exact same
    exact (mem_sdiff.mp good).2 (mem_filter.mpr ⟨mem_univ _,a*b⁻¹,(fun h => ne (mul_inv_eq_one.mp h)),
      P.map w.toEmbedding,mem_transport.mpr ⟨P,p,rfl⟩,Q.map w.toEmbedding,mem_transport.mpr ⟨Q,q,rfl⟩,hit⟩)

theorem packing_labellings_card (D : Finset (Finset X)) (w : X ≃ G) :
    (packingLabellings D G).card=(successfulLabels (transport w.toEmbedding D)).card := by
  let e : Perm G ≃ (X≃G) :=
    ⟨fun f => w.trans f,fun h => w.symm.trans h,(by intro f;ext x;simp),(by intro h;ext x;simp)⟩
  have eq : (successfulLabels (transport w.toEmbedding D)).map e.toEmbedding=packingLabellings D G := by
    ext h
    obtain ⟨f,rfl⟩ := e.surjective h
    rw [mem_map_equiv,e.symm_apply_apply]
    exact (packing_label_iff D w f).symm
  rw [←eq,card_map]

#print axioms packing_label_iff
#print axioms packing_labellings_card
end
end Erdos722.RegularPoisson
