import Erdos722FixedMatchingPairTargets
import Erdos722InvolutionFixedCounts

/-! Intersecting interchanged blocks have an invariant intersection. A target is
determined by that intersection and the unshared part of its first block. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]

theorem shift_twice {s : G} (ord : orderOf s=2) (A : Finset G) :
    rightImage (rightImage A s) s=A := by
  have h : s*s=1 := by simpa only [ord,pow_two] using pow_orderOf_eq_one s
  have one : Equiv.mulRight (1:G)=Equiv.refl G := by ext x; simp
  rw [right_image_mul,h,rightImage,one]
  exact Finset.map_refl

theorem inter_invariant [DecidableEq G] {s : G} (ord : orderOf s=2) (A : Finset G) :
    rightImage (A∩rightImage A s) s=A∩rightImage A s := by
  change (A∩rightImage A s).map (Equiv.mulRight s).toEmbedding=_
  rw [map_inter]
  change rightImage A s∩rightImage (rightImage A s) s=_
  rw [shift_twice ord,inter_comm]

variable [Fintype G]

theorem mem_prescribed_fixed {B : Finset G} {s : G} {k : ℕ} :
    B∈fixedBlocks s k ↔ B.card=k ∧ rightImage B s=B := by simp [fixedBlocks,rightImage]

variable [DecidableEq G]

def overlapTargets (s : G) (k i : ℕ) : Finset (Finset G×Finset G) :=
  univ.filter fun z => z.1.card=k ∧ z.2=rightImage z.1 s ∧ (z.1∩z.2).card=i

theorem overlap_target_bound {s : G} (ord : orderOf s=2) (k i : ℕ) :
    (overlapTargets s k i).card≤(Fintype.card G)^(i/2+(k-i)) := by
  classical
  let T := (fixedBlocks s i) ×ˢ ((univ : Finset G).powersetCard (k-i))
  let enc := fun z : Finset G×Finset G => (z.1∩z.2,z.1\z.2)
  have mem {z : Finset G×Finset G} (hz : z∈overlapTargets s k i) : enc z∈T := by
    obtain ⟨size,im,inc⟩ := (mem_filter.mp hz).2
    apply mem_product.mpr
    constructor
    · apply mem_prescribed_fixed.mpr
      refine ⟨inc,?_⟩
      change rightImage (z.1∩z.2) s=z.1∩z.2
      rw [im]
      exact inter_invariant ord z.1
    · exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_sdiff,inter_comm z.2 z.1,inc,size]⟩
  have restore (z : Finset G×Finset G) : (enc z).1∪(enc z).2=z.1 := by
    ext x
    simp [enc]
    tauto
  have inj : Set.InjOn enc ↑(overlapTargets s k i) := by
    intro z hz w hw eq
    have first := congrArg (fun p : Finset G×Finset G => p.1∪p.2) eq
    change (enc z).1∪(enc z).2=(enc w).1∪(enc w).2 at first
    rw [restore,restore] at first
    exact Prod.ext first ((mem_filter.mp hz).2.2.1.trans
      ((congrArg (fun B => rightImage B s) first).trans (mem_filter.mp hw).2.2.1.symm))
  have bound := card_le_card_of_injOn enc (fun _ h => mem h) inj
  have fb := fixed_blocks_card_le s i
  rw [ord] at fb
  have cap := (fb.trans (Nat.choose_le_pow _ _)).trans
    (Nat.pow_le_pow_left (Nat.div_le_self (Fintype.card G) 2) (i/2))
  calc
    _ ≤ T.card := bound
    _ = (fixedBlocks s i).card*(Fintype.card G).choose (k-i) := by simp [T]
    _ ≤ (Fintype.card G)^(i/2)*(Fintype.card G)^(k-i) := Nat.mul_le_mul cap (Nat.choose_le_pow _ _)
    _ = _ := (pow_add ..).symm

#print axioms shift_twice
#print axioms mem_prescribed_fixed
#print axioms inter_invariant
#print axioms overlapTargets
#print axioms overlap_target_bound
end
end Erdos722.PrescribedInvolution
