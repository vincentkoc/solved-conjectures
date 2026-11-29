import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-! Prime-parameter local roots of a quintic are equivalent to unit roots
at individual prime powers. -/
namespace Arxiv.«2211.10788».QuinticIndex

def fibre (a x : ℤ) := (x^3+a)*(x^2+x+1)
def UnitRoot (a : ℤ) (M : ℕ) := ∃ x : ℤ, IsCoprime x (M:ℤ) ∧ (M:ℤ)∣fibre a x
def PrimeRoots (a : ℤ) := ∀ M : ℕ, 0<M → ∀ B : ℕ,
  ∃ p : ℕ, B<p ∧ p.Prime ∧ (M:ℤ)∣fibre a p

theorem fibre_congr {x y T : ℤ} (h : x ≡ y [ZMOD T]) (a : ℤ) :
    fibre a x ≡ fibre a y [ZMOD T] :=
  ((h.pow 3).add_right a).mul (((h.pow 2).add h).add_right 1)

private theorem unit_congr {z x T : ℤ} (h : z ≡ x [ZMOD T]) (cp : IsCoprime x T) :
    IsCoprime z T := by
  obtain ⟨a,b,eq⟩ := cp
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨a,b+a*k,by linear_combination eq - a*hk⟩

private theorem combine_units {a : ℤ} {m n : ℕ} (cop : m.Coprime n)
    (left : UnitRoot a m) (right : UnitRoot a n) : UnitRoot a (m*n) := by
  obtain ⟨x,xu,xr⟩ := left
  obtain ⟨y,yu,yr⟩ := right
  obtain ⟨s,t,bez⟩ := cop.isCoprime
  let z := x*(t*n)+y*(s*m)
  have xm : z ≡ x [ZMOD m] := Int.modEq_iff_dvd.mpr
    ⟨s*(x-y),by dsimp [z];linear_combination -x*bez⟩
  have yn : z ≡ y [ZMOD n] := Int.modEq_iff_dvd.mpr
    ⟨t*(y-x),by dsimp [z];linear_combination -y*bez⟩
  refine ⟨z,by simpa only [Nat.cast_mul] using (unit_congr xm xu).mul_right (unit_congr yn yu),?_⟩
  simpa only [Nat.cast_mul] using cop.isCoprime.mul_dvd
    (Int.modEq_zero_iff_dvd.mp ((fibre_congr xm a).trans (Int.modEq_zero_iff_dvd.mpr xr)))
    (Int.modEq_zero_iff_dvd.mp ((fibre_congr yn a).trans (Int.modEq_zero_iff_dvd.mpr yr)))

theorem prime_roots_iff_unit_powers (a : ℤ) :
    PrimeRoots a ↔ ∀ p : ℕ, p.Prime → ∀ e : ℕ, UnitRoot a (p^(e+1)) := by
  constructor
  · intro hits p pp e
    obtain ⟨q,big,qp,hit⟩ := hits (p^(e+1)) (pow_pos pp.pos _) p
    have cop : q.Coprime p := qp.coprime_iff_not_dvd.mpr (fun dv => (Nat.not_dvd_of_pos_of_lt pp.pos big) dv)
    exact ⟨q,(cop.pow_right (e+1)).isCoprime,hit⟩
  · intro powers M mp B
    have all : UnitRoot a M := by
      induction M using Nat.recOnPrimeCoprime with
      | zero => omega
      | prime_pow p e pp =>
        cases e with
        | zero => exact ⟨1,⟨1,0,by simp⟩,by simp⟩
        | succ e => exact powers p pp e
      | coprime m n hm hn cop im in' => exact combine_units cop (im (by omega)) (in' (by omega))
    obtain ⟨x,unit,hit⟩ := all
    obtain ⟨q,big,qp,cls⟩ := Nat.forall_exists_prime_gt_and_zmodEq B mp.ne' unit
    exact ⟨q,big,qp,Int.modEq_zero_iff_dvd.mp ((fibre_congr cls a).trans (Int.modEq_zero_iff_dvd.mpr hit))⟩

#print axioms prime_roots_iff_unit_powers
end Arxiv.«2211.10788».QuinticIndex
