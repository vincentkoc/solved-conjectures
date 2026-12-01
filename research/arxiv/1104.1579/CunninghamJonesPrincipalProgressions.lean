import CunninghamJonesFourthSmoothMultiplier
import CunninghamJonesLocalExponentLift

/-! On a 5-smooth successor, the powers of 961 contain every principal
residue of the form 1 + 960u. -/

namespace CunninghamChain.CyclicJones

private theorem dyadic_principal_return {a n : ℕ} (hn : 0<n)
    (ret : (961 : ZMod (960*2^a))^n=1) : 2^a∣n := by
  cases a with
  | zero => simp
  | succ a =>
    have large : 1<961^n := Nat.one_lt_pow hn.ne' (by decide)
    have eq : 961^n ≡ 1 [MOD 960*2^(a+1)] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using ret)
    have dv := (Nat.modEq_iff_dvd' large.le).mp eq.symm
    have high : 2^(6+(a+1))∣961^n-1 := Dvd.dvd.trans (by
      refine ⟨15,?_⟩
      rw [pow_add];ring) dv
    have small : 128∣960*2^(a+1) := ⟨15*2^a,by rw [pow_succ];ring⟩
    have mod128 : (961:ZMod 128)^n=1 := by
      simpa only [map_pow,map_one,map_ofNat,map_natCast,Nat.cast_ofNat] using congrArg (ZMod.castHom small (ZMod 128)) ret
    have even : Even n := by
      rcases Nat.even_or_odd n with e|⟨k,h⟩
      · exact e
      · rw [h,pow_succ,pow_mul,show (961:ZMod 128)^2=1 by decide,one_pow,one_mul] at mod128
        exact False.elim ((by decide : (961:ZMod 128)≠1) mod128)
    have val := padicValNat.pow_two_sub_one (x:=961) (by decide) (by decide) hn.ne' even
    have bound := (padicValNat_dvd_iff_le (by omega : 961^n-1≠0)).mp high
    have v₁ : padicValNat 2 962=1 := valuation_test (by decide) (by decide) (by decide)
    have v₂ : padicValNat 2 960=6 := valuation_test (by decide) (by decide) (by decide)
    change padicValNat 2 (961^n-1)+1=padicValNat 2 962+padicValNat 2 960+padicValNat 2 n at val
    exact (padicValNat_dvd_iff_le hn.ne').mpr (by omega)

theorem principal_961 (a b c u : ℕ) :
    ∃ k : ℕ, (961:ZMod (30*smoothPart a b c))^k=1+960*(u:ZMod _) := by
  let L := smoothPart a b c
  have hl : 0<L := smooth_positive ..
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have cop : Nat.Coprime 961 (960*L) := (show Nat.Coprime 961 960 by decide).mul_right
    (coprime_smooth (by decide) (by decide) (by decide) a b c)
  have ord : L≤orderOf (961:ZMod (960*L)) := by
    apply order_from_returns cop (by positivity)
    intro n hn h
    have eqN : 961^n ≡ 1 [MOD 960*L] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
    have restrict (d : ℕ) (div : d∣960*L) : (961:ZMod d)^n=1 := by
      have e := (ZMod.natCast_eq_natCast_iff (961^n) 1 d).mpr (eqN.of_dvd div)
      simpa using e
    have h₂ := dyadic_principal_return hn (restrict (960*2^a) ⟨3^b*5^c,by dsimp [L,smoothPart];ring⟩)
    have h₃ := order_divides_return (q:=3) (b:=961) (H:=1) (M:=320) (k:=b)
      (by decide) (by decide) (by decide) (valuation_test (by decide) (by decide) (by decide)) hn
      (restrict _ ⟨2^a*5^c,by dsimp [L,smoothPart];ring⟩)
    have h₅ := order_divides_return (q:=5) (b:=961) (H:=1) (M:=192) (k:=c)
      (by decide) (by decide) (by decide) (valuation_test (by decide) (by decide) (by decide)) hn
      (restrict _ ⟨2^a*3^b,by dsimp [L,smoothPart];ring⟩)
    have ab := ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b
    have ac := (((show Nat.Coprime 2 5 by decide).pow_left a).mul_left
      ((show Nat.Coprime 3 5 by decide).pow_left b)).pow_right c
    exact ac.mul_dvd_of_dvd_of_dvd (ab.mul_dvd_of_dvd_of_dvd h₂ h₃) h₅
  have hc : 1+960*u ≡ 1 [MOD 960] := by simp [Nat.ModEq]
  obtain ⟨k,h⟩ := principal_coverage (m:=960) (b:=961) (c:=1+960*u) (by decide) hl
    (by decide) hc ord
  have div : 30*L∣960*L := ⟨32,by ring⟩
  refine ⟨k,?_⟩
  have eqN : 961^k ≡ 1+960*u [MOD 960*L] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
  have e := (ZMod.natCast_eq_natCast_iff (961^k) (1+960*u) (30*L)).mpr (eqN.of_dvd div)
  simpa [L] using e

#print axioms principal_961
end CunninghamChain.CyclicJones
