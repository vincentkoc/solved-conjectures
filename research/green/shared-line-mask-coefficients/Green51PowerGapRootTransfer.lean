import Green51OptimalSharedMaskLift
import Green51LineRepairPowerBounds
import Green51QuarterDimensionSplit

/-! # Transferring the parallel-line construction to binary cubes -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections Green33MultiplicityGraphLift
open scoped Classical Pointwise Topology

namespace Green51SharedLines

theorem mask_seed {c : ℕ} (B : Finset (Cube c)) (basis : B+B=univ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,∀ D : Finset (Cube (c+2*m)),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^(c+2*m))^(3/8-ε) →
      ∃ W : Finset (Cube (c+2*m)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*2^m := by
  classical
  filter_upwards [three_eighths_budget c (B.card+2) pos,eventually_ge_atTop 1] with m bounds pm
  intro D zero sparse
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have sz : Fintype.card K=2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m (by omega))
  have units : Fintype.card Kˣ=2^m-1 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_units,Nat.card_eq_fintype_card,sz]
  let a := m/4
  have width : 4*a ≤ m := by dsimp [a];omega
  have split : m-a+a=m := by omega
  obtain ⟨U,V,full,uc,vc,uu,vv⟩ := binary_split (K := K) (m-a) a (by rwa [split])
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
  obtain ⟨spare,dt⟩ := bounds.2 D.card sparse
  obtain ⟨space,mass,phase,extra,ext⟩ := quarter_geometry (R := B.card+2) (d := D.card)
    (n := c+2*m+1) bounds.1 width (by omega) spare dt
  have enough : Fintype.card (Cube c × (K × K)) < 2^(c+2*m+1) := by
    rw [order,pow_succ];have p : 0 < 2^(c+2*m) := by positivity
    omega
  obtain ⟨S,eq,cost⟩ := shared_mask cube_two B basis T nz U V full (2^(a-6)) (2^(4*a-2))
    (c+2*m+1) (by positivity) (by simpa only [sz,dc] using space) (by simpa only [dc] using mass)
    (by simpa only [dc,uu,vv,uc,vc,units,sz] using phase) enough
    (by simpa only [sz,uc,vc,dc] using extra) (by simpa only [sz,dc,Nat.add_assoc] using ext)
  refine ⟨S.image e.toAddMonoidHom,Green51RepeatedAxes.projected_mask e.toAddMonoidHom
    e.surjective D T S rel eq,card_image_le.trans (by simpa only [sz] using cost)⟩

end Green51SharedLines

#print axioms Green51SharedLines.mask_seed
