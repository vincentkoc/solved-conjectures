import CunninghamJonesCyclicPrincipalResidues

/-! Prime-power divisibility of return times of 121 in the principal residue classes. -/
namespace CunninghamChain.CyclicJones

theorem valuation_test {p k u : ℕ} [Fact p.Prime] (nz : u≠0) (yes : p^k∣u)
    (no : ¬p^(k+1)∣u) : padicValNat p u=k := by
  have lo := (padicValNat_dvd_iff_le nz).mp yes
  have hi : ¬k+1≤padicValNat p u := fun e => no ((padicValNat_dvd_iff_le nz).mpr e)
  omega

theorem odd_return {p a n : ℕ} [Fact p.Prime] (odd : Odd p) (pd : p∣30)
    (nod : ¬p^2∣120) (free : ¬p∣121) (hn : 0<n)
    (he : (121 : ZMod (30*p^a))^n=1) : p^a∣n := by
  have ret : 121^n ≡ 1 [MOD 30*p^a] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
  have big : 1<121^n := Nat.one_lt_pow hn.ne' (by decide)
  have div : 30*p^a∣121^n-1 := (Nat.modEq_iff_dvd' big.le).mp ret.symm
  have part : p^(a+1)∣30*p^a := by
    rw [pow_succ,mul_comm 30]
    exact Nat.mul_dvd_mul_left _ pd
  have lift := (padicValNat_dvd_iff_le (by omega : 121^n-1≠0)).mp (part.trans div)
  have val : padicValNat p 120=1 := valuation_test (by decide) (by simpa using pd.trans (by decide : 30∣120)) nod
  have lte := padicValNat.pow_sub_pow (x:=121) (y:=1) odd (by decide)
    (show p∣121-1 from pd.trans (by decide)) free hn.ne'
  simp only [one_pow,show 121-1=120 by decide,val] at lte
  exact (padicValNat_dvd_iff_le hn.ne').mpr (by omega)

theorem two_return {a n : ℕ} (hn : 0<n) (he : (121 : ZMod (120*2^a))^n=1) : 2^a∣n := by
  cases a with
  | zero => simp
  | succ a =>
    have ret : 121^n ≡ 1 [MOD 120*2^(a+1)] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
    have big : 1<121^n := Nat.one_lt_pow hn.ne' (by decide)
    have div := (Nat.modEq_iff_dvd' big.le).mp ret.symm
    have high : 2^(a+1+3)∣121^n-1 := Dvd.dvd.trans (by
      refine ⟨15,?_⟩
      rw [pow_add (2:ℕ) (a+1) 3];ring) div
    have small : 16∣120*2^(a+1) := ⟨15*2^a,by rw [pow_succ];ring⟩
    have mod16 : (121:ZMod 16)^n=1 := by
      simpa only [map_pow,map_one,map_ofNat] using congrArg (ZMod.castHom small (ZMod 16)) he
    have even : Even n := by
      rcases Nat.even_or_odd n with e|⟨k,h⟩
      · exact e
      · rw [h,pow_succ,pow_mul,show (121:ZMod 16)^2=1 by decide,one_pow,one_mul] at mod16
        exact False.elim ((by decide : (121:ZMod 16)≠1) mod16)
    have lte := padicValNat.pow_two_sub_one (x:=121) (by decide) (by decide) hn.ne' even
    have v₁ : padicValNat 2 122=1 := valuation_test (by decide) (by decide) (by decide)
    have v₂ : padicValNat 2 120=3 := valuation_test (by decide) (by decide) (by decide)
    have bound := (padicValNat_dvd_iff_le (by omega : 121^n-1≠0)).mp high
    exact (padicValNat_dvd_iff_le hn.ne').mpr (by change padicValNat 2 (121^n-1)+1=padicValNat 2 122+padicValNat 2 120+padicValNat 2 n at lte; omega)

#print axioms odd_return
#print axioms two_return
end CunninghamChain.CyclicJones
