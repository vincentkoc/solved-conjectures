import CunninghamJonesQuarticOrbitCertificates
import CunninghamJonesPrimitiveDegreeCount
import CunninghamJonesQuarticResidueFamilies

/-! Prime-order and degree certificates for the quartic residue test. -/
namespace CunninghamChain.JonesQuarticTest
open JonesDegreeTests Polynomial

def orderTest (q : ℕ) : Bool :=
  decide (3≤q ∧ q<16384) && smallPrime q && decide (modPower 2 q 14 (q-1) = 1%q) &&
    (List.range (q-2)).all fun i =>
      decide ((q-1)%(i+2) ≠ 0 ∨ modPower 2 q 14 ((q-1)/(i+2)) ≠ 1%q)

theorem orderTest_sound {q : ℕ} (ok : orderTest q=true) :
    q.Prime ∧ Odd q ∧ orderOf (2:ZMod q)=q-1 := by
  simp only [orderTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨lo,hi⟩,prime⟩,power⟩,tests⟩:=ok
  have pr:=smallPrime_sound prime
  refine ⟨pr,pr.odd_of_ne_two (by omega),?_⟩
  have castPow (n : ℕ) : (2:ZMod q)^n=1 ↔ (2^n)%q=1%q := by
    simpa only [Nat.ModEq,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (2^n) 1 q)
  have bound : q-1<2^14 := by norm_num;omega
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    ((castPow _).mpr (by rwa [modPower_correct _ _ _ _ bound] at power))
  intro e ep ed hit
  have ege:=ep.two_le
  have ele:=Nat.le_of_dvd (by omega) ed
  have test:=tests (e-2) (by omega)
  rw [Nat.sub_add_cancel ege] at test
  have bad:=test.resolve_left (not_not_intro (Nat.mod_eq_zero_of_dvd ed))
  rw [modPower_correct _ _ _ _ ((Nat.div_le_self ..).trans_lt bound)] at bad
  exact bad ((castPow _).mp hit)

def examplePrimeParts : List ℕ := [3,53,197,269,293,349,557,653,797,827,877,883,1427,1549,1669,1733,
  1997,2213,2267,2269,2309,2437,2677,2789,2843,3037,3187,3637,3643,3797,4003,4013,
  4157,4253,4397,4603,4987]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem examples_valid :
    examplePrimeParts.Nodup ∧ examplePrimeParts.length=37 ∧ examplePrimeParts.all
      (fun q => orderTest q && decide (4*q<20000) && admissible residueBank ((4*q)%957600))=true := by
  decide +kernel

#print axioms examples_valid
end CunninghamChain.JonesQuarticTest
