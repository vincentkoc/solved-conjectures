import Erdos722AllRankRegularAvoidance
import Erdos722PrescribedRegularGroupPacking

/-! Transfer the counting estimate to a prescribed Steiner system in the usual point coordinates. -/
namespace Erdos722.HigherRegularPacking
open Finset Filter Topology Equiv BlockRefinements RegularPacking CyclicPacking
open scoped Classical
noncomputable section

private theorem cancel_images {G : Type*} [Group G] {U V : Finset G} {a b : G}
    (h : U.map (Equiv.mulRight a).toEmbedding=V.map (Equiv.mulRight b).toEmbedding) :
    U.map (Equiv.mulRight (a*b⁻¹)).toEmbedding=V := by
  apply map_injective (Equiv.mulRight b).toEmbedding
  rw [Finset.map_map]
  have e : (Equiv.mulRight (a*b⁻¹)).toEmbedding.trans (Equiv.mulRight b).toEmbedding=(Equiv.mulRight a).toEmbedding := by
    ext x
    change x*(a*b⁻¹)*b=x*a
    group
  rwa [e]

theorem regular_copies_of_clear_label {X G : Type*} [Group G] (D : Finset (Finset X)) (w : X≃G)
    (non : D.Nonempty) (f : Perm G)
    (avoid : ∀ g : G,g≠1 → ∀ A∈transport w.toEmbedding D,∀ B∈transport w.toEmbedding D,
      ¬translateMatch A B (Equiv.mulRight g) f) : HasDisjointRightTranslates D G := by
  let e := w.trans f
  have comp (A : Finset X) : (A.map w.toEmbedding).map f.toEmbedding=A.map e.toEmbedding := Finset.map_map ..
  have dis (a b : G) (ne : a≠b) : Disjoint (regularCopy D e a) (regularCopy D e b) := by
    apply disjoint_left.mpr
    intro C ha hb
    obtain ⟨A,hA,za⟩ := mem_regularCopy.mp ha
    obtain ⟨B,hB,zb⟩ := mem_regularCopy.mp hb
    apply avoid (a*b⁻¹) (fun h => ne (mul_inv_eq_one.mp h)) _ (mem_transport.mpr ⟨A,hA,rfl⟩)
      _ (mem_transport.mpr ⟨B,hB,rfl⟩)
    unfold translateMatch
    rw [comp,comp]
    exact cancel_images (za.trans zb.symm)
  refine ⟨e,?_,dis⟩
  intro a b eq
  by_contra ne
  obtain ⟨A,hA⟩ := non
  have h : (A.map e.toEmbedding).map (Equiv.mulRight a).toEmbedding∈regularCopy D e a :=
    mem_regularCopy.mpr ⟨A,hA,rfl⟩
  exact disjoint_left.mp (dis a b ne) h (eq ▸ h)

theorem eventually_pack_every_prescribed_design {r k : ℕ} (rank : 2≤r) (large : 2*r<k) :
    ∀ᶠ v : ℕ in atTop,∀ (D : Finset (Finset (Fin v))),D.IsBlockDesign r k →
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v → HasDisjointRightTranslates D G := by
  filter_upwards [eventual_regular_avoidance rank large,eventually_ge_atTop r] with v avoid room
  intro D des G _ _ order
  let w : Fin v ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_fin,order])
  let T := transport w.toEmbedding D
  have d : T.IsBlockDesign r k := transport_equiv_design des w
  have thin (A) (a : A∈T) (B) (b : B∈T) (ne : A≠B) : (A∩B).card<r := by
    by_contra! big
    exact ne (unique_carrier d big a b inter_subset_left inter_subset_right)
  obtain ⟨f,good⟩ := avoid G order T d.1 thin
  have fit : r≤(univ : Finset (Fin v)).card := by simpa using room
  obtain ⟨U,_,size⟩ := exists_subset_card_eq fit
  obtain ⟨A,⟨a,_⟩,_⟩ := des.2 U size
  exact regular_copies_of_clear_label D w ⟨A,a⟩ f good

#print axioms regular_copies_of_clear_label
#print axioms eventually_pack_every_prescribed_design
end
end Erdos722.HigherRegularPacking
