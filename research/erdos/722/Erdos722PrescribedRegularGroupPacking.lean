import Erdos722EveryRegularLabelling
import Erdos722TransportedRefinements

/-! Right translations of any finite group, applied to a prescribed design under one labelling. -/
namespace Erdos722.RegularPacking
open Finset Equiv BlockRefinements CyclicPacking
open scoped Classical
noncomputable section
variable {X G : Type*} [Group G]

def regularCopy (D : Finset (Finset X)) (e : X ≃ G) (a : G) : Finset (Finset G) :=
  transport (Equiv.mulRight a).toEmbedding (transport e.toEmbedding D)

theorem mem_regularCopy {D : Finset (Finset X)} {e : X ≃ G} {a : G} {C : Finset G} :
    C∈regularCopy D e a ↔ ∃ A∈D,(A.map e.toEmbedding).map (Equiv.mulRight a).toEmbedding=C := by
  constructor
  · intro h
    obtain ⟨B,b,eq⟩ := mem_transport.mp h
    obtain ⟨A,ha,rfl⟩ := mem_transport.mp b
    exact ⟨A,ha,eq⟩
  · rintro ⟨A,ha,rfl⟩
    exact mem_transport.mpr ⟨_,mem_transport.mpr ⟨A,ha,rfl⟩,rfl⟩

theorem transport_equiv_design {Y : Type*} [Fintype X] [Fintype Y] {D : Finset (Finset X)}
    {t k : ℕ} (des : D.IsBlockDesign t k) (e : X ≃ Y) :
    (transport e.toEmbedding D).IsBlockDesign t k := by
  have loc := transport_local e.toEmbedding des
  rw [show (univ : Finset X).map e.toEmbedding=univ by simp] at loc
  exact ⟨fun A a => (loc.1 A a).2,fun T size => loc.2 T (subset_univ _) size⟩

theorem regular_copy_design [Fintype X] [Fintype G] {D : Finset (Finset X)} {t k : ℕ}
    (des : D.IsBlockDesign t k) (e : X ≃ G) (a : G) : (regularCopy D e a).IsBlockDesign t k :=
  transport_equiv_design (transport_equiv_design des e) (Equiv.mulRight a)

private theorem combine_right (A : Finset G) (g h : G) :
    (A.map (Equiv.mulRight g).toEmbedding).map (Equiv.mulRight h).toEmbedding=
      A.map (Equiv.mulRight (g*h)).toEmbedding := by
  rw [map_map]
  congr 1
  ext x
  exact mul_assoc x g h

private theorem cancel_right {A B : Finset G} {g h : G}
    (same : A.map (Equiv.mulRight g).toEmbedding=B.map (Equiv.mulRight h).toEmbedding) :
    A.map (Equiv.mulRight (g*h⁻¹)).toEmbedding=B := by
  have back := congrArg (fun T : Finset G => T.map (Equiv.mulRight h⁻¹).toEmbedding) same
  change (A.map _).map _=(B.map _).map _ at back
  rw [combine_right,combine_right,mul_inv_cancel] at back
  have id : (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G := by
    ext x
    change x*1=x
    simp
  simpa only [id,map_refl] using back

def HasDisjointRightTranslates (D : Finset (Finset X)) (G : Type*) [Group G] : Prop :=
  ∃ e : X ≃ G,Function.Injective (regularCopy D e) ∧
    ∀ a b:G,a≠b → Disjoint (regularCopy D e a) (regularCopy D e b)

theorem pack_prescribed_group [Fintype X] [Fintype G] {D : Finset (Finset X)} {k : ℕ}
    (des : D.IsBlockDesign 2 k) (five : 5≤k) (proper : k<Fintype.card X)
    (order : Fintype.card X=Fintype.card G) : HasDisjointRightTranslates D G := by
  let w : X ≃ G := Fintype.equivOfCardEq order
  obtain ⟨f,avoid⟩ := every_regular_pair_labelling (transport_equiv_design des w) five (order ▸ proper)
  let e := w.trans f
  have comp (A : Finset X) : (A.map w.toEmbedding).map f.toEmbedding=A.map e.toEmbedding := map_map ..
  have dis (a b : G) (ne : a≠b) : Disjoint (regularCopy D e a) (regularCopy D e b) := by
    apply disjoint_left.mpr
    intro C ha hb
    obtain ⟨A,hA,za⟩ := mem_regularCopy.mp ha
    obtain ⟨B,hB,zb⟩ := mem_regularCopy.mp hb
    have na : a*b⁻¹≠1 := fun eq => ne (mul_inv_eq_one.mp eq)
    apply avoid (a*b⁻¹) na _ (mem_transport.mpr ⟨A,hA,rfl⟩) _ (mem_transport.mpr ⟨B,hB,rfl⟩)
    unfold translateMatch
    rw [comp,comp]
    exact cancel_right (za.trans zb.symm)
  refine ⟨e,?_,dis⟩
  intro a b eq
  by_contra ne
  have nonempty : 2≤(univ : Finset X).card := by rw [card_univ];omega
  obtain ⟨T,_,two⟩ := exists_subset_card_eq nonempty
  obtain ⟨A,⟨ha,_⟩,_⟩ := des.2 T two
  have h : (A.map e.toEmbedding).map (Equiv.mulRight a).toEmbedding∈regularCopy D e a :=
    mem_regularCopy.mpr ⟨A,ha,rfl⟩
  exact disjoint_left.mp (dis a b ne) h (eq ▸ h)

#print axioms mem_regularCopy
#print axioms transport_equiv_design
#print axioms regular_copy_design
#print axioms pack_prescribed_group
end
end Erdos722.RegularPacking
