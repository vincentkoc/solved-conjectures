import Green39CyclicGaps

/-! # Counting a prescribed large gap in a fixed-size cyclic sample -/

open Finset Green39CyclicGaps Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39AnchoredGapCounts

noncomputable def block {p : ℕ} [NeZero p] (a : ZMod p) (m : ℕ) : Finset (ZMod p) :=
  (range (m+1)).image fun (i : ℕ) => a+(i:ZMod p)

def gap {p : ℕ} [NeZero p] (a : ZMod p) (m : ℕ) (A : Finset (ZMod p)) : Prop :=
  a ∈ A ∧ ∀ j < m, a+((j+1:ℕ):ZMod p) ∉ A

theorem block_card {p m : ℕ} [NeZero p] (a : ZMod p) (room : m<p) :
    (block a m).card=m+1 := by
  unfold block
  rw [card_image_of_injOn,card_range]
  intro i hi j hj same
  have eq : (i:ZMod p)=j := add_left_cancel same
  have vi := congrArg ZMod.val eq
  have ip : i<p := by have := mem_range.mp hi;omega
  have jp : j<p := by have := mem_range.mp hj;omega
  simpa only [ZMod.val_natCast_of_lt ip,ZMod.val_natCast_of_lt jp] using vi

theorem gap_count {p m k : ℕ} [NeZero p] (a : ZMod p) (room : m<p) :
    (good (gap a m) (k+1)).card ≤ (p-(m+1)).choose k := by
  classical
  let S := (block a m)ᶜ
  have maps (A : Finset (ZMod p)) (ha : A ∈ good (gap a m) (k+1)) :
      A.erase a ∈ S.powersetCard k := by
    obtain ⟨sz,ha0,hn⟩ := mem_good.mp ha
    apply mem_powersetCard.mpr
    constructor
    · intro b hb
      obtain ⟨diff,inA⟩ := mem_erase.mp hb
      apply mem_compl.mpr
      intro inB
      obtain ⟨i,hi,eq⟩ := (mem_image (s:=range (m+1)) (f:=fun (i:ℕ) => a+(i:ZMod p))).mp inB
      subst b
      cases i with
      | zero => simp at diff
      | succ i => exact hn i (by have := mem_range.mp hi;omega) inA
    · simp [card_erase_of_mem ha0,sz]
  have inj (A : Finset (ZMod p)) (ha : A∈good (gap a m) (k+1))
      (B : Finset (ZMod p)) (hb : B∈good (gap a m) (k+1)) (eq : A.erase a=B.erase a) : A=B := by
    have := congrArg (insert a) eq
    simpa only [insert_erase (mem_good.mp ha).2.1,insert_erase (mem_good.mp hb).2.1] using this
  calc
    _ ≤ (S.powersetCard k).card := card_le_card_of_injOn (s:=good (gap a m) (k+1)) (fun (A : Finset (ZMod p)) => A.erase a)
      (fun _ ha => maps _ ha) (fun _ ha _ hb eq => inj _ ha _ hb eq)
    _ = _ := by simp [S,card_compl,block_card a room,ZMod.card]

#print axioms block_card
#print axioms gap_count

end Green39AnchoredGapCounts
