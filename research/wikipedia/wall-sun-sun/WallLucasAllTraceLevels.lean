import WallLucasNormalizedIncrements
import WallLucasTraceDivisibility

/-! A single residue formula for all prime-power levels and all Lucas test indices. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

theorem tower_trace {p : ℕ} (ho : Odd p) (k m : ℕ) :
    (tracePoly m).eval (lucasNumber (p ^ k)) = lucasNumber (m * p ^ k) := by
  rw [trace_eval, ← multiple_trace (ho.pow (n := k)), Nat.mul_comm]

theorem normalized_tower {p : ℕ} (hp : p.Prime) (ho : Odd p) {a : ℤ}
    (ha : lucasNumber p - 1 = p * a) (k : ℕ) :
    ∃ u : ℤ, lucasNumber (p ^ k) ≡ 1 [ZMOD (p : ℤ)] ∧
      lucasNumber (p ^ (k + 1)) - lucasNumber (p ^ k) = (p : ℤ) ^ (k + 1) * u ∧
      (u : ZMod p) = (Nat.fib p : ZMod p) ^ k * (a : ZMod p) := by
  induction k with
  | zero =>
    refine ⟨a, ?_, ?_, by simp⟩
    · simp [lucasNumber, LucasSequence.V]
    · simpa [lucasNumber, LucasSequence.V] using ha
  | succ k ih =>
    obtain ⟨u,hx,delta,hu⟩ := ih
    obtain ⟨v,step,hv⟩ := vertical_step hp ho k hx delta
    have hd : (p : ℤ) ∣ lucasNumber (p ^ (k + 1)) - lucasNumber (p ^ k) := by
      rw [delta, pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have nx := (Int.modEq_iff_dvd.mpr hd).symm.trans hx
    have comm (j : ℕ) : p * p ^ j = p ^ (j + 1) := by rw [pow_succ, Nat.mul_comm]
    simp only [tower_trace ho, comm] at step
    refine ⟨v,nx,step,?_⟩
    rw [hv, hu, pow_succ]
    ring

theorem level_residue {p : ℕ} (hp : p.Prime) (ho : Odd p) {a : ℤ}
    (ha : lucasNumber p - 1 = p * a) (k m : ℕ) :
    ∃ w : ℤ, lucasNumber (m * p ^ (k + 1)) - lucasNumber (m * p ^ k) =
      (p : ℤ) ^ (k + 1) * w ∧ (w : ZMod p) =
        (m : ZMod p) * Nat.fib m * ((Nat.fib p : ZMod p)^k * (a : ZMod p)) := by
  obtain ⟨u,hx,diff,hu⟩ := normalized_tower hp ho ha k
  obtain ⟨w,delta,hw⟩ := horizontal_step k m hx diff
  exact ⟨w, by simpa only [tower_trace ho] using delta, by rw [hw, hu]⟩

theorem all_levels {p : ℕ} (hp : p.Prime) (ho : Odd p) (k m : ℕ) :
    lucasNumber (m * p ^ (k + 1)) ≡ lucasNumber (m * p ^ k) [ZMOD (p : ℤ)^(k+2)] ↔
      IsWallSunSunPrime p ∨ (p = 5 ∧ k ≠ 0) ∨ p ∣ m ∨ p ∣ Nat.fib m := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp (prime_trace hp).symm
  obtain ⟨w,hw,hz⟩ := level_residue hp ho ha k m
  have nz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have seed : (a : ZMod p) = 0 ↔ IsWallSunSunPrime p := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have eq : lucasNumber p ≡ 1 [ZMOD (p : ℤ)^2] ↔ (p : ℤ) ∣ a := by
      rw [Int.modEq_comm, Int.modEq_iff_dvd, ha, pow_two, mul_dvd_mul_iff_left nz]
    exact ⟨fun h => ⟨hp, eq.mpr h⟩, fun h => eq.mp h.lucasNumber_modeq⟩
  have slope : (Nat.fib p : ZMod p) = 0 ↔ p = 5 := by
    rw [ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      by_contra ne
      exact prime_slope hp ho ne h
    · rintro rfl
      decide
  rw [Int.modEq_comm, Int.modEq_iff_dvd, hw, pow_succ (p : ℤ) (k + 1),
    mul_dvd_mul_iff_left (pow_ne_zero _ nz), ← ZMod.intCast_zmod_eq_zero_iff_dvd, hz]
  simp only [mul_eq_zero, pow_eq_zero_iff', slope, seed, ZMod.natCast_eq_zero_iff]
  tauto

#print axioms WallSunSun.TraceCounts.tower_trace
#print axioms WallSunSun.TraceCounts.normalized_tower
#print axioms WallSunSun.TraceCounts.level_residue
#print axioms WallSunSun.TraceCounts.all_levels

end WallSunSun.TraceCounts
