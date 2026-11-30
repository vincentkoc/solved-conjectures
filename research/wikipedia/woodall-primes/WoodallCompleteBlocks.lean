import WoodallPrimitiveCharacters

/-! # Vanishing of every primitive Fourier mode in a full period -/

open Finset AddChar ZMod
namespace WoodallPrimes.ResidueDistribution

theorem rectangular_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t k : ℕ) :
    ∑ n ∈ range (t*k), f n = ∑ j ∈ range k, ∑ u ∈ range t, f (u+t*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp only [Nat.add_comm (t*k)]

theorem primitive_block {m a b g : ℕ} [NeZero m] (hm : 1 < m)
    (ha : a.Coprime m) (hg : g.Coprime m) :
    ∑ n ∈ range (m.totient*m), stdAddChar (value a b g n:ZMod m) = 0 := by
  have htpos := Nat.totient_pos.mpr (by omega : 0 < m)
  have htlt := Nat.totient_lt m hm
  have ht : (m.totient:ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt htpos htlt
  have hper : (g:ZMod m)^m.totient=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient hg)
  have hA := (ZMod.isUnit_iff_coprime a m).mpr ha
  have hG := (ZMod.isUnit_iff_coprime g m).mpr hg
  rw [rectangular_sum,Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  have hh := primitive_slice_cancellation (b:=b) hA hG ht hper u
  cases m with
  | zero => omega
  | succ m =>
    exact (Fin.sum_univ_eq_sum_range (fun j => stdAddChar
      (value a b g (u+(m+1).totient*j):ZMod (m+1))) (m+1)) ▸ hh

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.rectangular_sum
#print axioms WoodallPrimes.ResidueDistribution.primitive_block
