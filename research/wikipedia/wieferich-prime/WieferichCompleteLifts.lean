import WieferichLocalMoments

/-! Completeness of the prime-square lift detector at every positive base. -/
namespace WieferichPrime.BaseDensity
open Finset

theorem power_lift {x y p : ℕ} (h : x ≡ y [MOD p]) : x^p ≡ y^p [MOD p^2] := by
  have hi := Int.natCast_modEq_iff.mpr h
  apply Int.natCast_modEq_iff.mp
  push_cast
  apply Int.modEq_iff_dvd.mpr
  rw [←geom_sum₂_mul (y:ℤ) (x:ℤ) p,pow_two]
  exact mul_dvd_mul (dvd_geom_sum₂_self hi.dvd) hi.dvd

theorem canonical_iff_lift {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    IsWieferichPrimeBase a p ↔ a%p^2 ∈ lifts p := by
  refine ⟨fun hw => ?_, lift_is_wieferich hp⟩
  have h := hw.pow_modEq ha
  have small := h.of_dvd (dvd_pow_self p (by decide))
  have hpos : 0 < p-1 := by have := hp.one_lt; omega
  have hnz : a%p≠0 := by
    intro hz
    change a^(p-1)%p=1%p at small
    rw [Nat.pow_mod,hz,zero_pow hpos.ne',Nat.zero_mod,Nat.mod_eq_of_lt hp.one_lt] at small
    omega
  have ha' : a^p ≡ a [MOD p^2] := by
    have m := h.mul_right a
    simpa only [one_mul,←pow_succ,Nat.sub_add_cancel hp.one_lt.le] using m
  have lifted := power_lift (Nat.mod_modEq a p)
  exact mem_image.mpr ⟨a%p,mem_Ico.mpr ⟨Nat.pos_of_ne_zero hnz,Nat.mod_lt _ hp.pos⟩,
    lifted.trans ha'⟩

theorem score_eq_canonical {a : ℕ} (ha : a ≠ 0) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, signal p a) = ((S.filter (IsWieferichPrimeBase a)).card : ℝ) := by
  classical
  calc
    _ = ∑ p ∈ S, (if IsWieferichPrimeBase a p then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro p hp
      simp only [signal_eq (pr p hp),canonical_iff_lift (pr p hp) ha]
    _ = _ := by simp

#print axioms WieferichPrime.BaseDensity.power_lift
#print axioms WieferichPrime.BaseDensity.canonical_iff_lift
#print axioms WieferichPrime.BaseDensity.score_eq_canonical
end WieferichPrime.BaseDensity
