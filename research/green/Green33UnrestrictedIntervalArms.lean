import Green33VariableIntervalCells

/-! Long intervals can only arise from large parts at near-critical total size.
No part can qualify with itself, because unordered sums count the diagonal once. -/
open Finset
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N:ℕ} [NeZero N]

def nearCell (A B:Finset (ZMod N)) (L:ℕ) : Prop :=
  2≤L ∧ L≤N ∧ ∃ a:ZMod N,
    3000*(A.card*B.card)≤3001*L ∧ 2999*L≤3000*(rect A B∩cell a 1 L).card

omit [NeZero N] in
theorem small_cell {A B:Finset (ZMod N)} {L k:ℕ} (h:nearCell A B L)
    (total:k^2≤3*N) (a:256*A.card≤k) (b:256*B.card≤k) : qualifies A B L := by
  obtain ⟨long,_,z,cap,hit⟩ := h
  have count : (rect A B∩cell z 1 L).card≤A.card*B.card :=
    (card_le_card inter_subset_left).trans (card_image_le.trans_eq (card_product ..))
  have room : 20000*L≤N := by nlinarith only [Nat.mul_le_mul a b,count,hit,total]
  exact ⟨long,Or.inr room,z,cap,hit⟩

omit [NeZero N] in
theorem distinct_arms (A:Finset (ZMod N)) {L:ℕ} : ¬nearCell A A L := by
  rintro ⟨long,_,a,cap,hits⟩
  let addPair:Sym2 (ZMod N)→ZMod N := Sym2.lift ⟨(·+·),add_comm⟩
  have subset : rect A A⊆A.sym2.image addPair := by
    rintro z hz
    obtain ⟨⟨x,y⟩,mem,rfl⟩:=mem_image.mp hz
    exact mem_image.mpr ⟨Sym2.mk x y,mk_mem_sym2_iff.mpr (mem_product.mp mem),rfl⟩
  have bound : (rect A A∩cell a 1 L).card≤(A.card+1).choose 2 :=
    (card_le_card inter_subset_left).trans ((card_le_card subset).trans
      (card_image_le.trans_eq (card_sym2 A)))
  rw [Nat.choose_two_right,Nat.add_sub_cancel] at bound
  have twice : 2*(rect A A∩cell a 1 L).card≤(A.card+1)*A.card := by omega
  have large : 2≤A.card := by
    by_contra! small
    have h:=Nat.mul_le_mul (show A.card+1≤2 by omega) (show A.card≤1 by omega)
    omega
  nlinarith only [cap,hits,twice,Nat.mul_le_mul_left A.card large,large]

#print axioms small_cell
#print axioms distinct_arms
end Green33GeometricCells
