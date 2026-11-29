import CunninghamJonesDyadicCubicParameters

/-! Finite 2-adic certificates excluding cubic coefficients in intervals of Jones parameters. -/
namespace CunninghamChain.JonesShiftedFour
open Finset

/-- An odd lift of x³+6x = 11 modulo 2^e is the unique residue of every possible coordinate. -/
theorem cubic_residue {x r e : ℕ} (odd : Odd r) (root : r^3+6*r ≡ x^3+6*x [MOD 2^e]) :
    r ≡ x [MOD 2^e] := by
  let q : ℤ := (x:ℤ)^2+x*r+(r:ℤ)^2+6
  have qo : Odd q := by
    have pair : Even ((x:ℤ)^2+(x:ℤ)*r) := by
      rcases Nat.even_or_odd x with hx|hx
      · exact (show Even (x:ℤ) by exact_mod_cast hx).pow_of_ne_zero (by decide) |>.add ((show Even (x:ℤ) by exact_mod_cast hx).mul_right _)
      · have ox : Odd (x:ℤ) := by exact_mod_cast hx
        have or' : Odd (r:ℤ) := by exact_mod_cast odd
        exact (ox.pow).add_odd (ox.mul or')
    have or' : Odd (r:ℤ) := by exact_mod_cast odd
    exact (pair.add_odd (or'.pow)).add_even (by decide : Even (6:ℤ))
  have co : IsCoprime ((2:ℤ)^e) q := by
    obtain ⟨k,h⟩ := qo
    have two : IsCoprime (2:ℤ) q := ⟨-k,1,by omega⟩
    exact two.pow_left
  apply Nat.modEq_iff_dvd.mpr
  have h := Nat.modEq_iff_dvd.mp root
  push_cast at h ⊢
  apply co.dvd_of_dvd_mul_right
  have fact : ((x:ℤ)-r)*q=(x:ℤ)^3+6*x-((r:ℤ)^3+6*r) := by dsimp [q]; ring
  rw [fact]
  exact h

/-- The least residue bounds the integral coordinate from below and thereby excludes an exponent interval. -/
theorem no_cubic_window {e t r : ℕ} (low : e≤t+1) (odd : Odd r) (small : r<2^e)
    (root : r^3+6*r ≡ 11 [MOD 2^e]) (large : 9*2^(t+1)+11<r^3) : ¬cubicParameter t := by
  intro ht
  obtain ⟨x,_,eq⟩ := cubic_parameter_equation ht
  have dv := pow_dvd_pow 2 low
  have eqr : x^3+6*x ≡ 11 [MOD 2^e] := by
    rw [eq]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv 9)).add_right 11
  have same := cubic_residue odd (root.trans eqr.symm)
  change r%2^e=x%2^e at same
  rw [Nat.mod_eq_of_lt small] at same
  have bound := Nat.pow_le_pow_left (same ▸ Nat.mod_le x (2^e) : r ≤ x) 3
  omega

#print axioms cubic_residue
#print axioms no_cubic_window
end CunninghamChain.JonesShiftedFour
