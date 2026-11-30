import FormalConjectures.Wikipedia.WoodalPrimes
import Mathlib.Analysis.Fourier.ZMod

/-! # Character cancellation for affine exponential sequences -/

open Finset ZMod AddChar
namespace WoodallPrimes.ResidueDistribution

def value (a b g n : ℕ) := (a*n+b)*g^n

theorem on_slice {m a b g t : ℕ} (h : (g:ZMod m)^t=1) (u k : ℕ) :
    (value a b g (u+t*k):ZMod m) =
      (value a b g u:ZMod m)+(t:ZMod m)*a*(g:ZMod m)^u*k := by
  unfold value
  push_cast
  rw [pow_add,pow_mul,h,one_pow,mul_one]
  ring

set_option maxHeartbeats 600000 in
/-- Each residue of the exponent modulo a nonzero period contributes zero to
the primitive additive character sum over a full block. -/
theorem primitive_slice_cancellation {m a b g t : ℕ} [NeZero m]
    (ha : IsUnit (a:ZMod m)) (hg : IsUnit (g:ZMod m)) (ht : (t:ZMod m) ≠ 0)
    (hper : (g:ZMod m)^t=1) (u : ℕ) :
    ∑ j : ZMod m, stdAddChar (value a b g (u+t*j.val):ZMod m) = 0 := by
  simp_rw [on_slice hper,ZMod.natCast_zmod_val,map_add_eq_mul]
  rw [← Finset.mul_sum]
  have hcoeff : (t:ZMod m)*a*(g:ZMod m)^u ≠ 0 := by
    intro h
    have h1 := (hg.pow u).mul_right_cancel (show (t:ZMod m)*a*(g:ZMod m)^u=0*(g:ZMod m)^u by simpa using h)
    exact ht (ha.mul_right_cancel (show (t:ZMod m)*a=(0:ZMod m)*(a:ZMod m) by simpa using h1))
  rw [show (∑ j : ZMod m, stdAddChar ((t:ZMod m)*(a:ZMod m)*(g:ZMod m)^u*j))=0 from
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hcoeff),mul_zero]

theorem original_type : (type_of% WoodallPrimes.infinitely_many_woodall_primes) ↔
    {n : ℕ | 1<n ∧ (value 1 0 2 n-1).Prime}.Infinite := by simp [value]

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.on_slice
#print axioms WoodallPrimes.ResidueDistribution.primitive_slice_cancellation
#print axioms WoodallPrimes.ResidueDistribution.original_type
