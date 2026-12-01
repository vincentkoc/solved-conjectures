import Erdos478ShiftedFactorialSignMeans

/-! Localizing the second moment of a cyclic block average needs only
that the observation interval visits each residue at most once. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem no_wrap_injective (x : ZMod p) {L : ℕ} (fit : L≤p) :
    Set.InjOn (fun i : ℕ ↦ x+i) (range L : Set ℕ) := by
  intro i hi j hj eq
  have cast : (i:ZMod p)=j := add_left_cancel eq
  have ni := (mem_range.mp hi).trans_le fit
  have nj := (mem_range.mp hj).trans_le fit
  simpa only [ZMod.val_natCast_of_lt ni,ZMod.val_natCast_of_lt nj] using congrArg ZMod.val cast

theorem local_squares (g : ZMod p → ℤ) (x : ZMod p) {L : ℕ} (fit : L≤p) :
    (∑ i∈range L,g (x+i)^2)≤∑ a,g a^2 := by
  classical
  let T := (range L).image (fun i : ℕ ↦ x+i)
  have same : (∑ a∈T,g a^2)=∑ i∈range L,g (x+i)^2 := sum_image (no_wrap_injective x fit)
  rw [←same]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun a _ _ ↦ sq_nonneg (g a)

theorem localized_cauchy (g : ZMod p → ℤ) (x : ZMod p) {L : ℕ} (fit : L≤p) :
    (blockSum g L x)^2≤(L:ℤ)*∑ a,g a^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq (R:=ℤ) (range L) (fun _ ↦ 1) (fun i ↦ g (x+i))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (local_squares g x fit) (by positivity))

theorem local_block_energy (f : ZMod p → ℤ) (unit : ∀ x,f x^2=1) {L H : ℕ}
    (fit : L≤p) (pos : 0<H) (x : ZMod p)
    (off : ∀ a∈range H,∀ b∈range H,a≠b → (H:ℤ)*shiftedSum f a b≤p) :
    (blockSum (blockSum f H) L x)^2≤2*(L:ℤ)*H*p := by
  have total := block_variance_bound f unit H H off
  have hh : 0<(H:ℤ) := by exact_mod_cast pos
  have bounded : (∑ a,(blockSum f H a)^2)≤2*(H:ℤ)*p := by
    apply (mul_le_mul_iff_right₀ hh).mp
    nlinarith only [total]
  have loc := localized_cauchy (blockSum f H) x fit
  exact loc.trans (by simpa only [mul_left_comm (2:ℤ),mul_assoc] using
    mul_le_mul_of_nonneg_left bounded (show (0:ℤ)≤L by positivity))

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.no_wrap_injective
#print axioms Erdos478.LocalSignWindows.local_squares
#print axioms Erdos478.LocalSignWindows.localized_cauchy
#print axioms Erdos478.LocalSignWindows.local_block_energy
