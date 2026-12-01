import Green33BinarySyndromeTransport
import Green51LiftedSumsetProjections

/-! # Projecting exact masked roots from a characteristic-two field plane -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51RepeatedAxes

theorem projected_mask {V G : Type*} [AddCommGroup V] [AddCommGroup G] [Fintype V] [Fintype G]
    [DecidableEq V] [DecidableEq G] (P : V →+ G) (onto : Function.Surjective P)
    (D : Finset G) (T W : Finset V) (mem : ∀ x,x ∈ T ↔ P x ∈ D) (eq : W+W = Tᶜ) :
    W.image P + W.image P = Dᶜ := by
  rw [←Finset.image_add,eq]
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_compl.mpr (fun bad => mem_compl.mp hx ((mem _).mpr bad))
  · intro h
    obtain ⟨x,rfl⟩ := onto z
    exact mem_image.mpr ⟨x,mem_compl.mpr (fun bad => mem_compl.mp h ((mem _).mp bad)),rfl⟩

theorem project_cube {n m r k : ℕ} (pos : 0 < m) (dims : n+r=2*m) (D : Finset (Cube n))
    (zero : 0 ∉ D) (plane : ∀ T : Finset (GaloisField 2 m × GaloisField 2 m),
      0 ∉ T → T.card=D.card*2^r → ∃ W : Finset (GaloisField 2 m × GaloisField 2 m),
        (∀ z,z ∈ W+W ↔ z ∉ T) ∧ W.card ≤ k) :
    ∃ W : Finset (Cube n),W+W=Dᶜ ∧ W.card ≤ k := by
  classical
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have sz : Fintype.card K = 2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m pos.ne')
  have f2 (z : K × K) : z+z=0 := Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
  have two (z : Cube n × Cube r) : z+z=0 := Prod.ext (cube_two _) (cube_two _)
  have order : Fintype.card (K × K)=Fintype.card (Cube n × Cube r) := by
    simp only [Fintype.card_prod,cube_card,sz,←pow_add,dims,two_mul]
  obtain ⟨e⟩ := elementary_equiv f2 two order
  let P : (K × K) →+ Cube n := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  let T := (Green51PeriodicRoots.lift (H := Cube r) D).map e.symm.toEmbedding
  have tc : T.card = D.card * 2^r := by simp [T,Green51PeriodicRoots.lift_card,cube_card]
  have mem (z : K × K) : z ∈ T ↔ P z ∈ D := by
    change z ∈ (Green51PeriodicRoots.lift (H := Cube r) D).map e.toEquiv.symm.toEmbedding ↔ _
    rw [mem_map_equiv,Green51PeriodicRoots.lift_mem]
    rfl
  obtain ⟨W,eq,cost⟩ := plane T (fun h => zero (by simpa using (mem 0).mp h)) tc
  have onto : Function.Surjective P := fun x => ⟨e.symm (x,0),congrArg Prod.fst (e.apply_symm_apply (x,0))⟩
  exact ⟨W.image P,projected_mask P onto D T W mem (Finset.ext fun z => (eq z).trans mem_compl.symm),card_image_le.trans cost⟩

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.projected_mask
#print axioms Green51RepeatedAxes.project_cube
