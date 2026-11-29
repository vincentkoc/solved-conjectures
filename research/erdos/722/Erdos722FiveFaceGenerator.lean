import Erdos722FivePointFaceOrbits
import Erdos722SevenFixedSublineOrbits

/-! An explicit generator, its full free orbit, the complete membership
criterion, and the optimality bound on the original vertex set. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem five_point_face_generator {v : ℕ} {D : DesignFamily v} {A : Finset (Fin v)} {x : Fin v}
    (des : D.IsBlockDesign 2 5) (mem : A∈D) (hx : x∈A) :
    let U := A.erase x
    ∃ (g : Perm (Fin v)) (W : Finset (DesignFamily v)),U.card=4 ∧ W.card=v-4 ∧ D∈W ∧
      (∀ H∈W,H.IsBlockDesign 2 5) ∧ (∀ y∈U,g y=y) ∧
      (∀ y z : FreePoints U,∃ i<v-4,(g^i) y.val=z.val) ∧
      (∀ H,H∈W ↔ ∃ i<v-4,relabel (g^i) D=H) ∧
      Set.Pairwise (W : Set (DesignFamily v)) (fun H J => Disjoint H J) ∧
      (∀ H∈W,∃ y∉U,insert y U∈H) ∧
      ∀ V : Finset (DesignFamily v),Set.Pairwise (V : Set (DesignFamily v)) (fun H J => Disjoint H J) →
        (∀ H∈V,∃ y∉U,insert y U∈H) → V.card≤W.card := by
  let U := A.erase x
  have uc : U.card=4 := by rw [show U=A.erase x from rfl,card_erase_of_mem hx,des.1 A mem]
  have erased : (A.erase x).card=4 := uc
  let N := v-U.card
  have cap : 5≤v := by simpa only [des.1 _ mem,Fintype.card_fin] using card_le_univ A
  let : NeZero N := ⟨by dsimp [N];omega⟩
  obtain ⟨e,W,size,pack,disj,extend,membership,maximal⟩ := maximum_five_point_face_orbit des mem hx
  let g := pointTurn U e 1
  refine ⟨g,W,uc,size.trans (congrArg (v-·) uc),pack.original,pack.designs,
    fun _ hy => pointTurn_fixed _ _ _ hy,?_,?_,disj,extend,maximal⟩
  · intro y z
    exact (generator_transitive_free U e y z).imp fun i ⟨lt,hit⟩ => ⟨by omega,hit⟩
  · intro H
    rw [membership]
    constructor
    · rintro ⟨z,rfl⟩
      have lt := z.val_lt
      exact ⟨z.val,by omega,by rw [show g=pointTurn U e 1 from rfl,pointTurn_power,ZMod.natCast_zmod_val];rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨i,by rw [show g=pointTurn U e 1 from rfl,pointTurn_power];rfl⟩

#print axioms five_point_face_generator
end
end Erdos722.CyclicPacking
