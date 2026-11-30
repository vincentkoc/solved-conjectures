import Erdos478BinaryGapCertificates
import Erdos478GapFrobeniusPeriods
import Erdos478BinaryCubicGap

/-! A common nonconstant binary factor yields a nonfixed periodic
point in every splitting field of each admitted gap polynomial. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Function
noncomputable section

private theorem pow_at_remainder {K : Type*} [Monoid K] {w : K} {B : ℕ} (period : w ^ B = 1) (n : ℕ) :
    w ^ n = w ^ (n % B) := by
  calc
    _ = w ^ (n % B + B * (n / B)) := congrArg (w ^ ·) (Nat.mod_add_div n B).symm
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, mul_one]

theorem binary_residue_obstruction {d j k m : ℕ} (cert : binaryCertificate d j) (pos : 0 < j)
    (length : k = 2 * m + 1) (index : m % (2 ^ d - 1) = j) (cop : d.Coprime k) :
    residueObstruction 2 k := by
  intro R _ _ split
  let L := AlgebraicClosure R
  let φ : ZMod 2 →+* L := ZMod.castHom (dvd_refl 2) L
  let ψ := algebraMap R L
  obtain ⟨P, deg, divF, divH⟩ := cert
  have pd : 0 < (P.map φ).natDegree := by simpa using deg
  obtain ⟨a, root⟩ := IsAlgClosed.exists_root (P.map φ) (natDegree_pos_iff_degree_pos.mp pd).ne'
  have reduce (u : (ZMod 2)[X]) (du : P ∣ u) : (u.map φ).eval a = 0 :=
    root.dvd (map_dvd (Polynomial.mapRingHom φ) du)
  have pow_a : a ^ (2 ^ d) = a := by simpa [sub_eq_zero] using reduce _ divF
  let w := a * (a + 1)
  have base : a * w ^ j = 1 := by simpa [w, sub_eq_zero] using reduce _ divH
  have nz : w ≠ 0 := by
    intro hz
    simp [hz, zero_pow pos.ne'] at base
  have pow_w : w ^ (2 ^ d) = w := by
    dsimp [w]
    rw [mul_pow, add_pow_char_pow, pow_a, one_pow]
  have ord : w ^ (2 ^ d - 1) = 1 := by
    apply mul_right_cancel₀ nz
    rw [← pow_succ, one_mul, show 2 ^ d - 1 + 1 = 2 ^ d by have := Nat.two_pow_pos d; omega, pow_w]
  have hit : (descPochhammer L k - 1).eval a = 0 := by
    rw [length, eval_sub, eval_one, BinaryGap.odd_value, sub_eq_zero]
    change a * w ^ m = 1
    rw [pow_at_remainder ord, index, base]
  have nk : 0 < k := by omega
  have nonzero : (descPochhammer L k - 1) ≠ 0 := by
    have mon := (LocalSpacing.translated_degree L 0 nk).monic
    simpa only [LocalSpacing.translatedGap, Nat.cast_zero, taylor_zero] using mon.ne_zero
  have mapped : (descPochhammer R k - 1).map ψ = descPochhammer L k - 1 := by simp
  have mem : a ∈ ((descPochhammer R k - 1).map ψ).roots := by
    rw [mapped]
    exact (mem_roots nonzero).mpr hit
  rw [split.roots_map_of_injective ψ.injective] at mem
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp mem
  refine ⟨x, power_period_obstruction cop ?_ ?_⟩
  · change (fun y : R => y ^ 2)^[d] x = x
    rw [pow_iterate]
    apply ψ.injective
    simpa only [map_pow, hx] using pow_a
  · intro fixed
    have self : a ^ 2 = a := by simpa only [map_pow, hx] using congrArg ψ fixed
    rcases eq_zero_or_one_of_sq_eq_self self with h | h
    · exact nz (by simp [w, h])
    · exact nz (by simp [w, h, CharTwo.add_self_eq_zero])

#print axioms binary_residue_obstruction
end
end Erdos478.PrimeLengthSieve
