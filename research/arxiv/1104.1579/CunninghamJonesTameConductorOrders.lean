import CunninghamJonesMersenneOrder
import Mathlib.Data.Nat.GCD.Basic

/-! Order and divisibility identities for the conductors of tame Jones fields. -/
namespace CunninghamChain.JonesFactorCounting.TameFields

abbrev tameConductor (h : ℕ) := 2^h-1

theorem conductor_pos {h : ℕ} (hp : 0<h) : 0<tameConductor h := by
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')

theorem conductor_odd {h : ℕ} (hp : 0<h) : Odd (tameConductor h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have p : 0<2^k := by positivity
  unfold tameConductor
  rw [pow_succ];exact ⟨2^k-1,by omega⟩

theorem order_mod_conductor (n k : ℕ) : orderOf (2:ZMod n)∣k ↔ 2^k ≡ 1 [MOD n] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

theorem order_two_lcm (a b : ℕ) :
    orderOf (2:ZMod (a.lcm b))=(orderOf (2:ZMod a)).lcm (orderOf (2:ZMod b)) := by
  apply Nat.dvd_antisymm
  · apply (order_mod_conductor _ _).mpr
    exact Nat.mod_lcm ((order_mod_conductor _ _).mp (Nat.dvd_lcm_left ..))
      ((order_mod_conductor _ _).mp (Nat.dvd_lcm_right ..))
  · apply Nat.lcm_dvd
    · apply (order_mod_conductor _ _).mpr
      exact ((order_mod_conductor _ _).mp (dvd_refl _)).of_dvd (Nat.dvd_lcm_left a b)
    · apply (order_mod_conductor _ _).mpr
      exact ((order_mod_conductor _ _).mp (dvd_refl _)).of_dvd (Nat.dvd_lcm_right a b)

theorem conductor_gcd (h k : ℕ) : (tameConductor h).gcd (tameConductor k)=tameConductor (h.gcd k) :=
  Nat.pow_sub_one_gcd_pow_sub_one 2 h k

theorem conductor_dvd {h k : ℕ} (hp : 0<h) : tameConductor h∣tameConductor k ↔ h∣k := by
  have pos : 0<2^k := by positivity
  have test := order_mod_conductor (tameConductor h) k
  rw [show orderOf (2:ZMod (tameConductor h))=h from order_two_mersenne hp] at test
  have diff := Nat.modEq_iff_dvd' (n:=tameConductor h) (by omega : 1≤2^k)
  exact ⟨fun dv => test.mpr (diff.mpr dv).symm,fun dv => diff.mp (test.mp dv).symm⟩

#print axioms order_two_lcm
#print axioms conductor_dvd
end CunninghamChain.JonesFactorCounting.TameFields
