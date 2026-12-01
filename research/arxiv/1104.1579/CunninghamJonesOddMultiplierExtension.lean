import CunninghamJonesOddReturnCofactors
import CunninghamJonesFourthSmoothMultiplier

/-! Extend a dyadic common multiplier by odd local return exponents on
coprime cofactors, preserving its full observed residue modulo 61,440. -/
namespace CunninghamChain.CyclicJones

private theorem projected_power (L : ℕ) : (961:ZMod 61440)^L=1+960*(L:ZMod 61440) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    have z : (960:ZMod 61440)^2=0 := by decide
    linear_combination z*(L:ZMod 61440)

theorem mixed_multiplier {n m : ℕ} (large : 61440∣n) (cop : n.Coprime m)
    {e D : ℕ} (common : (11:ZMod n)^e=961) (odd : Odd D)
    (r₁ : 11^(16*D) ≡ 1 [MOD m]) (r₂ : 31^(2*D) ≡ 1 [MOD m]) :
    let div := large.trans (dvd_mul_right n m)
    ∃ t : ZMod (n*m), ZMod.castHom div (ZMod 61440) t=961 ∧
      (∃ i : ℕ,t=11^i) ∧ ∃ j : ℕ,t=31^j := by
  have dp : 0<D := by obtain ⟨v,hv⟩ := odd;omega
  let L := D^32
  have unit : D.Coprime 64 := by
    rw [show 64=2^6 by decide]
    exact (Nat.coprime_two_right.mpr odd).pow_right _
  have one : L ≡ 1 [MOD 64] := by
    simpa [L,show (64:ℕ).totient=32 by decide] using Nat.ModEq.pow_totient unit
  have divides : D∣L := dvd_pow_self D (by decide : 32≠0)
  have small : 64∣n := (show 64∣61440 by decide).trans large
  have he := congrArg (ZMod.castHom small (ZMod 64)) common
  have exp : (11:ZMod 64)^e=1 := by
    simp only [map_pow,map_ofNat] at he
    exact he.trans (by decide)
  have ord : orderOf (11:ZMod 64)=16 := by
    apply (orderOf_eq_iff (by decide : 0<16)).mpr
    refine ⟨by decide,?_⟩
    intro i hi hpos
    interval_cases i <;> decide
  have de : 16∣e := ord ▸ orderOf_dvd_of_pow_eq_one exp
  have rg : 961^L ≡ 11^(e*L) [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [pow_mul,common]
  have rm : 961^L ≡ 11^(e*L) [MOD m] := by
    have left := extend_return r₂ (Nat.mul_dvd_mul_left 2 divides)
    have right := extend_return r₁ (Nat.mul_dvd_mul de divides)
    exact (show 961^L ≡ 1 [MOD m] by simpa only [pow_mul,show 31^2=961 by decide] using left).trans right.symm
  let div := large.trans (dvd_mul_right n m)
  refine ⟨(961:ZMod (n*m))^L,?_,⟨e*L,?_⟩,2*L,?_⟩
  · rw [map_pow,map_ofNat,projected_power]
    obtain ⟨k,hk⟩ : 64∣L-1 := (Nat.modEq_iff_dvd' (show 1≤L by
      exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ dp.ne'))).mp one.symm
    have succ : L=1+64*k := by have hpos : 0<L := pow_pos dp 32;omega
    rw [succ]
    push_cast
    have z : (960:ZMod 61440)*64=0 := by decide
    linear_combination z*(k:ZMod 61440)
  · have both := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨rg,rm⟩
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr both
  · rw [pow_mul,show (31:ZMod (n*m))^2=961 by norm_num]

#print axioms mixed_multiplier
end CunninghamChain.CyclicJones
