import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-! Unit roots of a split quadratic, assembled across coprime moduli. -/
namespace Arxiv.«2211.10788».QuadraticIndex

private theorem coprime_of_congruent {z x t : ℤ} (h : z ≡ x [ZMOD t])
    (unit : IsCoprime x t) : IsCoprime z t := by
  obtain ⟨a,b,eq⟩ := unit
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨a,b+a*k,by linear_combination eq - a*hk⟩

private theorem product_dvd_of_congruent {z x t u v : ℤ} (h : z ≡ x [ZMOD t])
    (sol : t ∣ (x-u)*(x-v)) : t ∣ (z-u)*(z-v) := by
  have same := (h.sub_right u).mul (h.sub_right v)
  exact Int.modEq_zero_iff_dvd.mp (same.trans (Int.modEq_zero_iff_dvd.mpr sol))

/-- A pair of coprime signed integer roots supplies a unit root modulo
each positive modulus, even when neither root is a unit modulo the whole modulus. -/
theorem unit_root {u v : ℤ} (cop : IsCoprime u v) (T : ℕ) (tp : 0<T) :
    ∃ x : ℤ, IsCoprime x (T:ℤ) ∧ (T:ℤ) ∣ (x-u)*(x-v) := by
  induction T using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k pp =>
    have alt : IsCoprime u (p:ℤ) ∨ IsCoprime v (p:ℤ) := by
      have cv : u.natAbs.Coprime v.natAbs := Int.isCoprime_iff_gcd_eq_one.mp cop
      have unit (a : ℤ) (h : ¬p∣a.natAbs) : IsCoprime a (p:ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (pp.coprime_iff_not_dvd.mpr h).symm
      by_cases h : p∣u.natAbs
      · exact Or.inr (unit v (fun hv => pp.not_dvd_one (cv ▸ Nat.dvd_gcd h hv)))
      · exact Or.inl (unit u h)
    rcases alt with h|h
    · exact ⟨u,by simpa only [Nat.cast_pow] using h.pow_right,by simp⟩
    · exact ⟨v,by simpa only [Nat.cast_pow] using h.pow_right,by simp⟩
  | coprime a b ha hb ab ia ib =>
    obtain ⟨x,ux,sx⟩ := ia (by omega)
    obtain ⟨y,uy,sy⟩ := ib (by omega)
    obtain ⟨l,m,bez⟩ := ab.isCoprime
    let z := x*(m*b)+y*(l*a)
    have xa : z ≡ x [ZMOD a] := Int.modEq_iff_dvd.mpr
      ⟨l*(x-y),by dsimp [z]; linear_combination -x*bez⟩
    have yb : z ≡ y [ZMOD b] := Int.modEq_iff_dvd.mpr
      ⟨m*(y-x),by dsimp [z]; linear_combination -y*bez⟩
    refine ⟨z,by simpa only [Nat.cast_mul] using
      (coprime_of_congruent xa ux).mul_right (coprime_of_congruent yb uy),?_⟩
    simpa only [Nat.cast_mul] using ab.isCoprime.mul_dvd
      (product_dvd_of_congruent xa sx) (product_dvd_of_congruent yb sy)

#print axioms unit_root
end Arxiv.«2211.10788».QuadraticIndex
