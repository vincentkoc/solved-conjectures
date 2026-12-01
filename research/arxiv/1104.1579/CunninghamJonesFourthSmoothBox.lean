import CunninghamJonesFourthPeriodObstructions
import CunninghamJonesFourthSmoothMultiplier

/-! A reducible degree one below a positive multiple of thirty with no prime
divisors outside 2, 3 and 5 lies in an explicit box of 336 exponent triples. -/
namespace CunninghamChain.CyclicJones

theorem smooth_box {j a b c : ℕ} (deg : j+1=30*smoothPart a b c)
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    a≤13 ∧ b≤5 ∧ c≤3 := by
  have pos := smooth_positive a b c
  have cls : 30∣j+1 := ⟨_,deg⟩
  have cop (d : ℕ) (base : d.Coprime 30) (two : d.Coprime 2) (three : d.Coprime 3)
      (five : d.Coprime 5) : d.Coprime (j+1) := deg ▸ base.mul_right (coprime_smooth two three five a b c)
  obtain ⟨k,first⟩ : ∃ k : ℕ, (11:ZMod (j+1))^k=961 := deg ▸ smooth_common_power a b c
  have ret : (961:ZMod (j+1))^periodBound=1 := by
    by_contra no
    exact red (common_multiplier_exclusion (by omega) cls
      (cop 11 (by decide) (by decide) (by decide) (by decide))
      (cop 31 (by decide) (by decide) (by decide) (by decide))
      first.symm (show (961:ZMod (j+1))=31^2 by norm_num) no)
  obtain ⟨n₂,n₃,n₅⟩ := no_large_divisors ret
  rw [deg] at n₂ n₃ n₅
  have dv₂ : 2^(a+1)∣30*smoothPart a b c := ⟨15*3^b*5^c,by unfold smoothPart;rw [pow_succ];ring⟩
  have dv₃ : 3^(b+1)∣30*smoothPart a b c := ⟨10*2^a*5^c,by unfold smoothPart;rw [pow_succ];ring⟩
  have dv₅ : 5^(c+1)∣30*smoothPart a b c := ⟨6*2^a*3^b,by unfold smoothPart;rw [pow_succ];ring⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    exact n₂ ((show 2^15∣2^(a+1) from pow_dvd_pow _ (by omega)).trans dv₂)
  · by_contra! bad
    exact n₃ ((show 3^7∣3^(b+1) from pow_dvd_pow _ (by omega)).trans dv₃)
  · by_contra! bad
    exact n₅ ((show 5^5∣5^(c+1) from pow_dvd_pow _ (by omega)).trans dv₅)

#print axioms smooth_box
end CunninghamChain.CyclicJones
