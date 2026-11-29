import Erdos722MaximalFillingParameters
import Erdos722PointCharacterSubgroups
import Erdos722FourRowExclusion

/-! # Forbidden intersections inside the full labelled point group -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def jointCut (g : Gauge d) (L : Datum d →+ Fibre) : Subgroup (Perm (Fin (4*2^d))) where
  carrier := {p | ∃ v,L v=0 ∧ pointMap g v=p}
  one_mem' := ⟨0,map_zero _,pointMap_zero g⟩
  mul_mem' := by
    rintro _ _ ⟨v,h,rfl⟩ ⟨w,k,rfl⟩
    exact ⟨v+w,by rw [map_add,h,k,zero_add],pointMap_add ..⟩
  inv_mem' := by
    rintro _ ⟨v,h,rfl⟩
    refine ⟨-v,by rw [map_neg,h,neg_zero],?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [←pointMap_add,neg_add_cancel,pointMap_zero]

theorem joint_mem (g : Gauge d) (L : Datum d →+ Fibre) (v : Datum d) :
    pointMap g v∈jointCut g L ↔ L v=0 :=
  ⟨fun ⟨_,h,eq⟩ => (pointMap_injective g eq) ▸ h,fun h => ⟨v,h,rfl⟩⟩

theorem joint_forbidden (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (L : Datum d →+ Fibre) (rows : IndependentRows L) (b : AllFillings d) :
    automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)≠jointCut g L := by
  intro eq
  apply independent_exclusion hd g u L rows b
  intro v
  have inside := (centre_points hd g u _).mpr ⟨v,rfl⟩
  have both : pointMap g v∈automorphisms (design d hd b) ↔ pointMap g v∈
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b) :=
    ⟨fun h => ⟨inside,h⟩,fun h => h.2⟩
  exact (labelledShift_mem hd b (field g v)).symm.trans (both.trans (eq ▸ joint_mem g L v))

theorem joint_inside (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (L : Datum d →+ Fibre) :
    jointCut g L≤automorphisms (design d hd (cosets g u)) := by
  rintro p ⟨v,_,rfl⟩
  exact (centre_points hd g u _).mpr ⟨v,rfl⟩

theorem joint_card (g : Gauge d) (L : Datum d →+ Fibre) : Nat.card (jointCut g L)=Nat.card L.ker := by
  let e : L.ker → jointCut g L := fun v => ⟨pointMap g v.val,v, v.prop,rfl⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective e ?_)
  constructor
  · intro a b eq
    exact Subtype.ext (pointMap_injective g (congrArg Subtype.val eq))
  · rintro ⟨p,v,h,rfl⟩
    exact ⟨⟨v,h⟩,rfl⟩

theorem joint_index (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (L : Datum d →+ Fibre)
    (onto : Function.Surjective L) :
    (jointCut g L).relIndex (automorphisms (design d hd (cosets g u)))=4 := by
  let A := automorphisms (design d hd (cosets g u))
  let K := jointCut g L
  have size : Nat.card K*K.relIndex A=Nat.card A := by
    simpa only [Subgroup.relIndex_bot_left] using
      (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup (Perm (Fin (4*2^d)))) K A bot_le (joint_inside hd g u L))
  have ker := L.ker.card_mul_index
  rw [AddSubgroup.index_ker, L.range_eq_top.mpr onto, Nat.card_congr (AddSubgroup.topEquiv (G:=Fibre)).toEquiv] at ker
  have count : Nat.card (Datum d)=4^(d+1) := by simp [Datum,Fibre]
  rw [show Nat.card Fibre=4 by simp [Fibre],count] at ker
  change Nat.card (jointCut g L)*K.relIndex A=Nat.card (automorphisms (design d hd (cosets g u))) at size
  rw [joint_card,coset_group_order hd g u] at size
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (size.trans ker.symm)

#print axioms joint_index
#print axioms joint_forbidden
#print axioms joint_card
end
end Erdos722.IndexFourMotions
