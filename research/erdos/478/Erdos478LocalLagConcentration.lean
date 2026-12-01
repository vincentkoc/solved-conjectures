import Erdos478ShiftedIntervalBoundaries

/-! The total interval energy bounds every starting point whenever the
interval and shift lengths satisfy two explicit scale inequalities. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem local_mean (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) (x : ZMod p) {L H M : ℕ}
    (fit : L≤p) (pos : 0<H) (energy : 8*M^2*p≤H*L) (boundary : 4*M*H≤L)
    (off : ∀ a∈range H,∀ b∈range H,a≠b → (H:ℤ)*shiftedSum f a b≤p) :
    (M:ℤ)*|blockSum f L x|≤L := by
  let W := blockSum f L x
  let B := blockSum (blockSum f H) L x
  have eh : 8*(M:ℤ)^2*p≤(H:ℤ)*L := by exact_mod_cast energy
  have bh : 4*(M:ℤ)*H≤L := by exact_mod_cast boundary
  have en : B^2≤2*(L:ℤ)*H*p := local_block_energy f unit fit pos x off
  have err : |(H:ℤ)*W-B|≤2*(H:ℤ)^2 := window_averaging_error f unit L H x
  have part : 2*(M:ℤ)*|B|≤(H:ℤ)*L := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_abs]
    have c := mul_le_mul_of_nonneg_left en (sq_nonneg (2*(M:ℤ)))
    have b := mul_le_mul_of_nonneg_right eh (show 0≤(H:ℤ)*L by positivity)
    nlinarith only [c,b]
  have tri : (H:ℤ)*|W|≤2*(H:ℤ)^2+|B| := by
    calc
      _ = |(H:ℤ)*W| := by rw [abs_mul,abs_of_nonneg (show (0:ℤ)≤H by positivity)]
      _ = |((H:ℤ)*W-B)+B| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add err le_rfl)
  have scaled := mul_le_mul_of_nonneg_left tri (show 0≤2*(M:ℤ) by positivity)
  have edge := mul_le_mul_of_nonneg_right bh (show (0:ℤ)≤H by positivity)
  apply (mul_le_mul_iff_right₀ (show 0<(H:ℤ) by exact_mod_cast pos)).mp
  change (H:ℤ)*((M:ℤ)*|W|)≤(H:ℤ)*L
  nlinarith only [scaled,edge,part]

theorem masked_local_mean (S : Finset ℕ) (ne : S.Nonempty) (K L H M : ℕ) (x : ZMod p)
    (height : ∀ i∈S,i≤K) (large : shiftCutoff S K H≤p) (fit : L≤p) (pos : 0<H)
    (energy : 8*M^2*p≤H*L) (boundary : 4*M*H≤L) :
    (M:ℤ)*|blockSum (word p S) L x|≤L :=
  local_mean _ (word_sq p S) x fit pos energy boundary (off_diagonal p S ne K H height large)

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.local_mean
#print axioms Erdos478.LocalSignWindows.masked_local_mean
