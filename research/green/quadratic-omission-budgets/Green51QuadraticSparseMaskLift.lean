import Green51QuadraticSeedRoom
import Green51SummedProjectionLift
import Green51SparseMaskSeedTransport

/-! # Lifting a fixed binary basis with an omitted set of prescribed sums -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33MultiplicityGraphLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem quadratic_mask_seed {c : ℕ} (B : Finset (Cube c)) (basis : B+B=univ) :
    ∀ᶠ m : ℕ in atTop,∀ D : Finset (Cube (c+2*m)),0 ∉ D →
      seedRate c (B.card+2)*(m+1)^2*D.card ≤ 2^m →
      ∃ W : Finset (Cube (c+2*m)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*2^m := by
  classical
  filter_upwards [quadratic_seed_room c (B.card+2)] with m bounds
  obtain ⟨large,b,bp,enoughWidth,small⟩ := bounds
  intro D zero sparse
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have sz : Fintype.card K=2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m (by omega))
  have two (z : Cube c × (K × K)) : z+z=0 := Prod.ext (cube_two _) (Prod.ext
    (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _))
  have order : Fintype.card (Cube c × (K × K))=2^(c+2*m) := by
    rw [Fintype.card_prod,Fintype.card_prod,sz,cube_card,←pow_add,←pow_add];congr 1;omega
  obtain ⟨e⟩ := elementary_equiv two cube_two (order.trans (cube_card _).symm)
  let T := D.map e.symm.toEmbedding
  have dc : T.card=D.card := card_map _
  have rel (z : Cube c × (K × K)) : z ∈ T ↔ e z ∈ D := by
    change z ∈ D.map e.toEquiv.symm.toEmbedding ↔ _
    rw [mem_map_equiv];rfl
  have nz : 0 ∉ T := fun z => zero (by simpa using (rel 0).mp z)
  let L := m/2-6-b
  obtain ⟨space,pairs,axes,thin,extra,ext⟩ := summed_room (R := B.card+2) (d := D.card)
    (n := c+2*m+1) large bp (by omega) enoughWidth (small _ sparse)
  have enough : Fintype.card (Cube c × (K × K)) < 2^(c+2*m+1) := by
    rw [order,pow_succ];have p : 0 < 2^(c+2*m) := by positivity
    omega
  obtain ⟨S,eq,cost⟩ := summed_mask cube_two B basis T nz m b L (2^(m-2)) (c+2*m+1) sz
    (by simpa only [dc,sz] using space) (by simpa only [dc,L] using pairs) axes
    (by simpa only [dc] using thin) enough (by simpa only [dc,sz,L] using extra)
    (by simpa only [dc,sz,Nat.add_assoc] using ext)
  refine ⟨S.image e.toAddMonoidHom,Green51RepeatedAxes.projected_mask e.toAddMonoidHom
    e.surjective D T S rel eq,card_image_le.trans (by simpa only [sz] using cost)⟩

end Green51SharedLines

#print axioms Green51SharedLines.quadratic_mask_seed
