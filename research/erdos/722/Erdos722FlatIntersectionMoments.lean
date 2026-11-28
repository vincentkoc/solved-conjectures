import Erdos722AffineStarBlockLayout
import Erdos722BinaryFlatExtension

/-! # Intersection numbers of a Steiner quadruple system with a binary affine flat -/
namespace Erdos722.BinaryFlats
open Finset QuadCompletion FourPoint AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Finset (Finset I)}

def meets (H : Finset (Finset I)) (C : Finset I) (j : ℕ) := (H.filter (fun B => (B∩C).card=j)).card

theorem flag_moment (design : H.IsBlockDesign 3 4) (C : Finset I) {k : ℕ} (small : k≤3) :
    (4-k).choose (3-k)*(∑ B∈H, (B∩C).card.choose k)=C.card.choose k*(Fintype.card I-k).choose (3-k) := by
  let T := C.powersetCard k
  have inside (B : Finset I) : (B∩C).powersetCard k=T.filter (·⊆B) := by
    ext A
    simp only [T,mem_powersetCard,mem_filter,subset_inter_iff]
    tauto
  have flip : (∑ B∈H, (B∩C).card.choose k)=∑ A∈T, (H.filter (A⊆·)).card := by
    calc
      _=∑ B∈H, ∑ A∈T, if A⊆B then 1 else 0 := by
        apply sum_congr rfl
        intro B _
        rw [←card_powersetCard,inside,sum_boole,Nat.cast_id]
      _=∑ A∈T, ∑ B∈H, if A⊆B then 1 else 0 := sum_comm
      _=_ := by simp only [sum_boole,Nat.cast_id]
  rw [flip,mul_sum]
  have term (A) (h : A∈T) := sqs_flags design A (by rw [(mem_powersetCard.mp h).2];exact small)
  rw [sum_congr rfl (fun A h => by simpa only [(mem_powersetCard.mp h).2] using term A h),
    sum_const,nsmul_eq_mul,Nat.cast_id,show T.card=C.card.choose k from card_powersetCard ..]

omit [Fintype I] in
theorem grouped_moment (design : H.IsBlockDesign 3 4) (C : Finset I) (k : ℕ) :
    ∑ B∈H, (B∩C).card.choose k = ∑ j∈range 5, meets H C j*j.choose k := by
  have cap (B : Finset I) (hB : B∈H) : (B∩C).card∈range 5 :=
    mem_range.mpr ((card_le_card inter_subset_left).trans_lt (by rw [design.1 B hB];decide))
  have expand := sum_fiberwise_of_maps_to' cap (fun j => j.choose k)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,meets] using expand.symm

theorem no_three {d : ℕ} {C : Finset (Cube d)} (law : Closed C) : meets (cubeRule d).blocks C 3=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨block,count⟩ := mem_filter.mp hB
  let Q := cubeRule d
  obtain ⟨x,y,z,xy,xz,yz,h⟩ := card_eq_three.mp count
  have points (u) (hu : u∈({x,y,z} : Finset (Cube d))) := mem_inter.mp (h ▸ hu : u∈B∩C)
  have px := points x (by simp)
  have py := points y (by simp)
  have pz := points z (by simp)
  have fourth := ((Q.mem_blocks B).mp block).2 x px.1 y py.1 z pz.1
  have in3 : Q.complete x y z∈B∩C := mem_inter.mpr ⟨fourth,law x px.2 y py.2 z pz.2⟩
  rw [h] at in3
  exact Q.fresh xy xz yz in3

#print axioms meets
#print axioms flag_moment
#print axioms grouped_moment
#print axioms no_three
end
end Erdos722.BinaryFlats
