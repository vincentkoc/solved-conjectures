import CunninghamJonesFourthMultiplier

/-! Three finite order checks for the common multiplier. -/
namespace CunninghamChain.CyclicJones

private theorem fast_pow {R : Type*} [Monoid R] (x : R) (n : ℕ) :
    npowBinRec n x=x^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem small_period_obstructions :
    (961 : ZMod 32768)^periodBound≠1 ∧ (961 : ZMod 2187)^periodBound≠1 ∧
    (961 : ZMod 3125)^periodBound≠1 := by
  simp_rw [←fast_pow]
  decide +kernel

theorem no_large_divisors {N : ℕ} (rt : (961:ZMod N)^periodBound=1) :
    ¬32768∣N ∧ ¬2187∣N ∧ ¬3125∣N := by
  have go (d : ℕ) (div : d∣N) : (961:ZMod d)^periodBound=1 := by
    simpa only [map_pow,map_ofNat,map_one] using congrArg (ZMod.castHom div (ZMod d)) rt
  obtain ⟨two,three,five⟩ := small_period_obstructions
  exact ⟨fun h => two (go _ h),fun h => three (go _ h),fun h => five (go _ h)⟩

#print axioms small_period_obstructions
#print axioms no_large_divisors
end CunninghamChain.CyclicJones
