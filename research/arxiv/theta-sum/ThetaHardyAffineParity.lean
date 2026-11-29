import ThetaHardyFlipTerms

/-! A complete odd residue block of an affine parity wave has sum one. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyAffineParity

def parity (n : ℕ) : ℤ := (-1)^n
def wave {c : ℕ} (a : ZMod c) (v : (ZMod c)ˣ) (n : ℕ) := parity (a+v*(n:ZMod c)).val

lemma range_parity {c : ℕ} (ho : c%2=1) : ∑ i ∈ range c, parity i=1 := by
  have g := geom_sum_mul (-1:ℤ) c
  have h : (-1:ℤ)^c= -1 := by rw [neg_one_pow_eq_ite];simp [Nat.even_iff,show c%2≠0 by omega]
  rw [h] at g
  unfold parity
  linarith only [g]

theorem block {c : ℕ} (ho : c%2=1) (a : ZMod c) (v : (ZMod c)ˣ) (b : ℕ) :
    ∑ i ∈ range c, wave a v (b+i)=1 := by
  let : NeZero c := ⟨by omega⟩
  let key (i : ℕ) := (a+v*((b+i:ℕ):ZMod c)).val
  have inj : Set.InjOn key (range c) := by
    intro i hi j hj he
    have h := congrArg (fun n : ℕ => (n:ZMod c)) he
    dsimp only [key] at h
    simp only [ZMod.natCast_zmod_val,Nat.cast_add] at h
    have eq := add_left_cancel (v.isUnit.mul_left_cancel (add_left_cancel h))
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val eq
  have cover : (range c).image key=range c := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (ZMod.val_lt _)
    · rw [card_image_of_injOn inj]
  have re := sum_image (f:=parity) inj
  rw [cover,range_parity ho] at re
  exact re.symm

lemma values {c : ℕ} (a : ZMod c) (v : (ZMod c)ˣ) (n : ℕ) : |wave a v n|=1 := by simp [wave,parity,abs_pow]

#print axioms block
end Arxiv.«2501.03234».ThetaHardyAffineParity
