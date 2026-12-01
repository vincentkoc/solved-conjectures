import EulerPowerDyadicHeight
import Mathlib.FieldTheory.Finite.Basic

/-! A prime-power modulus that counts the unit terms in a sum of like powers. -/

set_option pp.fullNames true

namespace EulerSumOfPowers.Height

theorem prime_power_indicator {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (period : p-1 ∣ k)
    (x : ℕ) : x^k ≡ (if p ∣ x then 0 else 1) [MOD p^(padicValNat p k+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  have bound : padicValNat p k+1 ≤ k :=
    (padicValNat_le_nat_log k).trans_lt (Nat.log_lt_self p hk.ne')
  split_ifs with h
  · exact Nat.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow p bound).trans (pow_dvd_pow_of_dvd h k))
  · have pred : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
      (by have := hp.two_le; omega)
    have together := ((hp.coprime_iff_not_dvd.mpr pred).pow_left (padicValNat p k)).mul_dvd_of_dvd_of_dvd
      (show p^padicValNat p k ∣ k from pow_padicValNat_dvd) period
    rw [← Nat.totient_prime_pow_succ hp] at together
    obtain ⟨t,e⟩ := together
    have unit := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right (padicValNat p k+1)
    have eqn := (Nat.ModEq.pow_totient unit).pow t
    simpa only [←pow_mul,←e,one_pow] using eqn

/-- Passing to the (p-1)st powers of the two unit bases turns their difference into
a multiple of p^(k-v_p(k)), uniformly in their residue ratio. -/
theorem prime_signed_power {p k a b : ℕ} (hp : p.Prime) (odd : Odd p) (hk : 0 < k)
    (period : p-1 ∣ k) (lt : a < b) (ua : ¬p ∣ a) (ub : ¬p ∣ b)
    (gap : p^k ∣ b^k-a^k) : p^(k-padicValNat p k) ∣ b^(p-1)-a^(p-1) := by
  let : Fact p.Prime := ⟨hp⟩
  have pred : 0 < p-1 := by have := hp.two_le; omega
  obtain ⟨m,hm⟩ := period
  have hm₀ : m ≠ 0 := by intro h; simp [hm,h] at hk
  have pl := Nat.pow_lt_pow_left lt pred.ne'
  have residues (x : ℕ) (u : ¬p ∣ x) : x^(p-1) ≡ 1 [MOD p] := by
    simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr u).symm
  have div := (Nat.modEq_iff_dvd' pl.le).mp ((residues a ua).trans (residues b ub).symm)
  have np : ¬p ∣ b^(p-1) := fun h => ub (hp.dvd_of_dvd_pow h)
  have val := padicValNat.pow_sub_pow odd pl div np hm₀
  rw [←pow_mul,←pow_mul,←hm] at val
  have orig := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left lt hk.ne'))).mp gap
  have nm : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt pred (by have := hp.two_le; omega)
  have vm : padicValNat p k = padicValNat p m := by
    rw [hm,padicValNat.mul pred.ne' hm₀,padicValNat.eq_zero_of_not_dvd nm,zero_add]
  exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt pl)).mpr (by omega)

end EulerSumOfPowers.Height

#print axioms EulerSumOfPowers.Height.prime_power_indicator
#print axioms EulerSumOfPowers.Height.prime_signed_power
