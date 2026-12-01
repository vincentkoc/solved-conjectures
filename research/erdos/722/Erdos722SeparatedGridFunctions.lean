import Erdos722GridCoordinateAxes

/-! Along a full target line each scalar coordinate is constant or
takes zero somewhere. This forces separation of rows and columns. -/
namespace Erdos722.TransversalGrids
open Set SublinePencils
variable {S L : Type*} [Field S] [Field L]

def blend {F : Type*} [Field F] (a b : F×F) (t : F) : F×F :=
  (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))

theorem point_blend (F : Subfield L) (o u v : L) (a b : F×F) (t : F) :
    point F o u v (blend a b t)=point F o u v a+(t:L)*(point F o u v b-point F o u v a) := by
  dsimp [point,blend];ring

omit [Field S] in
theorem grid_interpolates (F : Subfield L) {o u v : L} (pi : Function.Injective (point F o u v))
    (g : S → L) (z : S → F×F) (rep : ∀ i,g i=point F o u v (z i)) (st : straight F g)
    {i j : S} (ne : i≠j) (t : F) : ∃ k,z k=blend (z i) (z j) t := by
  have on : point F o u v (blend (z i) (z j) t)∈line F (g i) (g j) :=
    ⟨t,by rw [rep,rep,point_blend]⟩
  obtain ⟨k,hk⟩ := (st i j ne).symm ▸ on
  exact ⟨k,pi ((rep k).symm.trans hk)⟩

omit [Field S] in
theorem constant_off_axis {F : Type*} [Field F] (y : S → F) (never : ∀ i,y i≠0)
    (fill : ∀ i j : S,i≠j → ∀ t : F,∃ k,y k=y i+t*(y j-y i)) (i j : S) : y i=y j := by
  by_contra ne
  have ij : i≠j := fun eq ↦ ne (congrArg y eq)
  have h : y j-y i≠0 := sub_ne_zero.mpr (fun eq ↦ ne eq.symm)
  obtain ⟨k,hk⟩ := fill i j ij (-y i/(y j-y i))
  exact never k (by rw [hk,div_mul_cancel₀ _ h,add_neg_cancel])

theorem separated_grid (F : Subfield L) (g : S → S → L) (test : gridTests F g)
    {o u v : L} (pi : Function.Injective (point F o u v)) (z : S → S → F×F)
    (rep : ∀ i j,g i j=point F o u v (z i j))
    (axes : (∀ i j,(z i j).2=0 ↔ j=0) ∧ (∀ i j,(z i j).1=0 ↔ i=0)) (i j : S) :
    z i j=((z i 0).1,(z 0 j).2) := by
  apply Prod.ext
  · by_cases hz : i=0
    · exact ((axes.2 i j).mpr hz).trans ((axes.2 i 0).mpr hz).symm
    · apply constant_off_axis (fun k ↦ (z i k).1) (fun k h ↦ hz ((axes.2 i k).mp h))
      intro k l ne t
      obtain ⟨m,hm⟩ := grid_interpolates F pi (g i) (z i) (rep i) (test.2.1 i) ne t
      exact ⟨m,congrArg Prod.fst hm⟩
  · by_cases hz : j=0
    · exact ((axes.1 i j).mpr hz).trans ((axes.1 0 j).mpr hz).symm
    · apply constant_off_axis (fun k ↦ (z k j).2) (fun k h ↦ hz ((axes.1 k j).mp h))
      intro k l ne t
      obtain ⟨m,hm⟩ := grid_interpolates F pi (fun x ↦ g x j) (fun x ↦ z x j) (fun x ↦ rep x j) (test.1 j) ne t
      exact ⟨m,congrArg Prod.snd hm⟩

#print axioms blend
#print axioms point_blend
#print axioms grid_interpolates
#print axioms constant_off_axis
#print axioms separated_grid
end Erdos722.TransversalGrids
