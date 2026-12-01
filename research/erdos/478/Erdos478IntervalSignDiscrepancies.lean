import Erdos478MovingSignWindowCutoffs

/-! All patterns of logarithmically growing order are nearly equidistributed
even in every cyclic observation window at the stated relative length. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

theorem growing_cyclic_windows (k L : ℕ) (large : movingThreshold k≤p) (fit : L≤p)
    (long : p≤2^k*L) (S : Finset ℕ) (sub : S⊆range k) (x : ZMod p) (e : ℕ → ℤ)
    (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    ((k+1:ℕ):ℤ)*|(2:ℤ)^S.card*countWindow p x L S e-L|≤L := by
  let H := movingShifts k
  let Q := 2^S.card*(k+1)
  have pB : 0<2^k := by positivity
  have sL : S.card≤k := (card_le_card sub).trans_eq (card_range _)
  have qB : Q≤(k+1)*2^k := by dsimp [Q];rw [mul_comm];gcongr;decide
  obtain ⟨room,margin⟩ := moving_room k
  have bound : 4*Q*H≤L := by
    apply Nat.le_of_mul_le_mul_right _ pB
    calc
      _ ≤ 4*((k+1)*2^k)*H*2^k := by gcongr
      _ ≤ _ := margin.trans (large.trans (by simpa only [mul_comm L] using long))
  have en : 8*Q^2*p≤H*L := by
    calc
      _ ≤ 8*((k+1)*2^k)^2*(2^k*L) := by gcongr
      _ = _ := by dsimp [H,movingShifts];ring
  apply interval_discrepancy p x L S e signs (k+1)
  intro U us ne
  have ht (i : ℕ) (hi : i∈U) : i≤k := (mem_range.mp (sub (us hi))).le
  have cut := (all_lag_cutoffs (k:=k) (H:=H) ((card_le_card us).trans sL)).trans (room.trans large)
  have step := masked_local_mean U ne k L H Q x ht cut fit (by dsimp [H,movingShifts];positivity) en bound
  simpa only [Q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using step

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.growing_cyclic_windows
