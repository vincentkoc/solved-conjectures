import HosoyaBezoutRootLifts
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Unit roots modulo all prime powers and simultaneous testing at
arbitrarily large prime arguments of an integral polynomial. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial

def UnitRoot (f : ℤ[X]) (m : ℕ) : Prop :=
  ∃ a : ℤ, IsCoprime a (m:ℤ) ∧ (m:ℤ) ∣ f.eval a

def PrimeIntersective (f : ℤ[X]) : Prop := ∀ m : ℕ, 0 < m → UnitRoot f m

theorem polynomial_congr (f : ℤ[X]) {a b : ℤ} {m : ℕ} (h : a ≡ b [ZMOD m]) :
    f.eval a ≡ f.eval b [ZMOD m] := by
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  have hr := (ZMod.intCast_eq_intCast_iff ..).mpr h
  simpa [eval₂_at_intCast] using congrArg (f.eval₂ (Int.castRingHom (ZMod m))) hr

theorem join_unit_roots {f : ℤ[X]} {m n : ℕ} (cp : m.Coprime n)
    (hm : UnitRoot f m) (hn : UnitRoot f n) : UnitRoot f (m*n) := by
  obtain ⟨a,au,fa⟩ := hm
  obtain ⟨b,bu,fb⟩ := hn
  obtain ⟨s,t,bez⟩ := cp.isCoprime
  let z := a*(t*n)+b*(s*m)
  have za : z ≡ a [ZMOD m] := Int.modEq_iff_dvd.mpr ⟨s*(a-b),by dsimp [z];linear_combination -a*bez⟩
  have zb : z ≡ b [ZMOD n] := Int.modEq_iff_dvd.mpr ⟨t*(b-a),by dsimp [z];linear_combination -b*bez⟩
  refine ⟨z,by simpa only [Nat.cast_mul] using (root_class_unit za au).mul_right (root_class_unit zb bu),?_⟩
  simpa only [Nat.cast_mul] using cp.isCoprime.mul_dvd
    (Int.modEq_zero_iff_dvd.mp ((polynomial_congr f za).trans (Int.modEq_zero_iff_dvd.mpr fa)))
    (Int.modEq_zero_iff_dvd.mp ((polynomial_congr f zb).trans (Int.modEq_zero_iff_dvd.mpr fb)))

theorem prime_power_test (f : ℤ[X]) :
    PrimeIntersective f ↔ ∀ p : ℕ, p.Prime → ∀ e : ℕ, UnitRoot f (p^(e+1)) := by
  constructor
  · exact fun h p hp e => h _ (pow_pos hp.pos _)
  · intro h m pos
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e hp =>
      cases e with
      | zero => exact ⟨1,⟨1,0,by simp⟩,by simp⟩
      | succ e => exact h p hp e
    | coprime m n a b cp ih ij => exact join_unit_roots cp (ih (by omega)) (ij (by omega))

theorem cofinal_prime_roots (f : ℤ[X]) :
    PrimeIntersective f ↔ ∀ m : ℕ, 0 < m → ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ p.Prime ∧ (m:ℤ) ∣ f.eval p := by
  constructor
  · intro h m mp B
    obtain ⟨a,hu,ha⟩ := h m mp
    obtain ⟨p,big,pr,cl⟩ := Nat.forall_exists_prime_gt_and_zmodEq B mp.ne' hu
    exact ⟨p,big,pr,Int.modEq_zero_iff_dvd.mp ((polynomial_congr f cl).trans (Int.modEq_zero_iff_dvd.mpr ha))⟩
  · intro h m mp
    obtain ⟨p,big,pr,hit⟩ := h m mp m
    have cp := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp big)
    exact ⟨p,cp.isCoprime,hit⟩

#print axioms prime_power_test
#print axioms cofinal_prime_roots
end Arxiv.«2211.10788».PrimeFibre
