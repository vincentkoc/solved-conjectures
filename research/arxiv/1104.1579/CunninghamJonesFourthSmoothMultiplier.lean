import CunninghamJonesFourthOddLifts

/-! The residues 11 and 31 have a common multiplier 961 at every 5-smooth
period divisible by thirty. -/
namespace CunninghamChain.CyclicJones

def smoothPart (a b c : ℕ) : ℕ := 2^a*3^b*5^c

theorem smooth_positive (a b c : ℕ) : 0<smoothPart a b c := by unfold smoothPart; positivity

theorem coprime_smooth {d : ℕ} (h₂ : d.Coprime 2) (h₃ : d.Coprime 3) (h₅ : d.Coprime 5)
    (a b c : ℕ) : d.Coprime (smoothPart a b c) :=
  ((h₂.pow_right a).mul_right (h₃.pow_right b)).mul_right (h₅.pow_right c)

theorem smooth_common_power (a b c : ℕ) :
    ∃ k : ℕ, (11:ZMod (30*smoothPart a b c))^k=961 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let L := smoothPart a b c
  have hl : 0 < L := smooth_positive ..
  have cop : Nat.Coprime 121 (120*L) := (show Nat.Coprime 121 120 by decide).mul_right
    (coprime_smooth (by decide) (by decide) (by decide) a b c)
  have ord : L≤orderOf (121:ZMod (120*L)) := by
    apply order_from_returns cop (by positivity)
    intro n hn h
    have restrict (d : ℕ) (div : d∣120*L) : (121:ZMod d)^n=1 := by
      simpa only [map_pow,map_one,map_natCast,Nat.cast_ofNat,map_ofNat] using congrArg (ZMod.castHom div (ZMod d)) h
    have h₂ := two_return hn (restrict (120*2^a) ⟨3^b*5^c,by dsimp [L,smoothPart];ring⟩)
    have h₃ := odd_return (p:=3) (by decide) (by decide) (by decide) (by decide) hn
      (restrict (30*3^b) ⟨4*2^a*5^c,by dsimp [L,smoothPart];ring⟩)
    have h₅ := odd_return (p:=5) (by decide) (by decide) (by decide) (by decide) hn
      (restrict (30*5^c) ⟨4*2^a*3^b,by dsimp [L,smoothPart];ring⟩)
    have ab : (2^a).Coprime (3^b) := ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
    have ac : (2^a*3^b).Coprime (5^c) :=
      (((show Nat.Coprime 2 5 by decide).pow_left _).mul_left
        ((show Nat.Coprime 3 5 by decide).pow_left _)).pow_right _
    exact ac.mul_dvd_of_dvd_of_dvd (ab.mul_dvd_of_dvd_of_dvd h₂ h₃) h₅
  obtain ⟨k,h⟩ := principal_coverage (m:=120) (b:=121) (c:=961) (by decide) hl
    (by decide) (by decide) ord
  have small : 30*L∣120*L := ⟨4,by ring⟩
  have smallEq := congrArg (ZMod.castHom small (ZMod (30*L))) h
  refine ⟨2*k,?_⟩
  rw [pow_mul,show (11:ZMod (30*smoothPart a b c))^2=121 by norm_num]
  simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat,L] using smallEq

#print axioms smooth_common_power
end CunninghamChain.CyclicJones
