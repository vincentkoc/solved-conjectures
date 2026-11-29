import Green35SidonSimpleRootCancellation

namespace Green33RuzsaRows
open Finset Polynomial Green35SidonCharacterPatterns
open scoped Polynomial

/-- A simple rational root controls a complete quadratic character sum of
degree at most six, uniformly in the coefficients. -/
theorem sextic_bound {p : ℕ} [Fact p.Prime] (large : 256≤p) (f : (ZMod p)[X])
    (deg : f.natDegree≤6) (a : ZMod p) (root : f.rootMultiplicity a=1) :
    |∑ y : ZMod p,quadraticChar (ZMod p) (f.eval y)| ≤ 80*(p.sqrt:ℤ) := by
  let m := p.sqrt/8
  have low : 16≤p.sqrt := Nat.le_sqrt'.mpr large
  have mp : 2≤m := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr low
  have fit : 8*m≤p.sqrt := Nat.mul_div_le ..
  have next : p.sqrt<8*(m+1) := Nat.lt_mul_div_succ p.sqrt (by decide)
  have cap : p.sqrt+1≤12*m := by omega
  have high : p≤144*m^2 := by
    have h := Nat.pow_le_pow_left cap 2
    have k := Nat.lt_succ_sqrt p
    nlinarith only [h,k]
  have base : 64*m^2≤p := by
    have h := Nat.pow_le_pow_left fit 2
    nlinarith only [h,Nat.sqrt_le' p]
  have room : 2*width m 6+3≤p := by
    unfold width
    nlinarith only [base,mp,Nat.mul_le_mul mp mp,Nat.mul_le_mul_left m mp]
  have raw := simple_root_cancellation (by omega : 0<m) room f deg a root
  have mi : (2:ℤ)≤m := by exact_mod_cast mp
  have hi : (p:ℤ)≤144*(m:ℤ)^2 := by exact_mod_cast high
  have small : |∑ y : ZMod p,quadraticChar (ZMod p) (f.eval y)|≤640*(m:ℤ) := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0<2*(m:ℤ))).mp
    unfold width at raw
    push_cast at raw
    nlinarith only [raw,hi,mi,mul_nonneg (sub_nonneg.mpr mi) (show (0:ℤ)≤m by positivity)]
  have within : (8:ℤ)*m≤p.sqrt := by exact_mod_cast fit
  linarith

#print axioms sextic_bound
end Green33RuzsaRows
