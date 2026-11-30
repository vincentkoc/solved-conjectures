import BunyakovskyRoughProgression
import BunyakovskyPolynomialHeight

/-! # Almost-prime values under the fixed-divisor hypothesis -/

open Finset Polynomial CunninghamChain.BrunBlocks

namespace Bunyakovsky.AlmostPrimeValues

/-- The number of prime factors is counted with multiplicity. Each of those
prime factors exceeds both a prescribed cutoff and a fixed power of the input. -/
theorem rough_almost_prime_values (f : ℤ[X]) (hs : SchinzelCondition {f}) (B : ℕ) :
    {n : ℕ | let y := (f.eval (n : ℤ)).natAbs
      Nat.IsAtMostAlmostPrime ((324*f.natDegree+32)*f.natDegree+1) y ∧
      ∀ p : ℕ, p.Prime → p ∣ y → B < p ∧ n < p^(324*f.natDegree+33)}.Infinite := by
  classical
  let d := f.natDegree
  let L := 324*d+32
  obtain ⟨b,W,hW,hprog⟩ := rough_progression f hs
  let A := ∑ i ∈ f.support, (f.coeff i).natAbs
  let C := A*(b+W)^d
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨z,t,hz,ht,htL,free⟩ := hprog (x+B+C+b+W+2)
  let n := b+W*t
  let y := (f.eval (n : ℤ)).natAbs
  have hp : 1 < z := by omega
  have ht' : 1 ≤ t := by omega
  have hn : t ≤ n := (Nat.le_mul_of_pos_left t hW).trans (Nat.le_add_left _ _)
  have hn' : n ≤ (b+W)*t := by
    dsimp [n]; rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht') _
  have hsize : y ≤ z^(L*d+1) := by
    calc
      y ≤ A*n^d := evaluation_bound f n (by omega)
      _ ≤ A*((b+W)*t)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' d)
      _ = C*t^d := by dsimp [C]; rw [mul_pow,mul_assoc]
      _ ≤ z*(z^L)^d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left htL d)
      _ = _ := by rw [pow_succ z (L*d), pow_mul, mul_comm]
  have hr (p : ℕ) (hpp : p.Prime) (hd : p ∣ y) : z < p := by
    by_contra! hle
    apply free p hpp hle
    have h : (p:ℤ) ∣ f.eval (n:ℤ) := Int.natCast_dvd.mpr hd
    simpa [n] using h
  have hy : y ≠ 0 := by
    intro h
    have := hr 2 Nat.prime_two (h ▸ dvd_zero _)
    omega
  have hnz : n ≤ z^(L+1) := by
    apply hn'.trans
    rw [pow_succ, Nat.mul_comm (z^L)]
    exact Nat.mul_le_mul (by omega) htL
  refine ⟨n,⟨rough_factor_count hp hy hsize hr,?_⟩,by omega⟩
  intro p hpp hd
  have h := hr p hpp hd
  exact ⟨by omega,hnz.trans_lt (Nat.pow_lt_pow_left h (by dsimp [L]; omega))⟩

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.rough_almost_prime_values
