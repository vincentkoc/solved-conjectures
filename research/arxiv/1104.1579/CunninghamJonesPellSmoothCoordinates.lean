import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! A fixed Pell equation has only finitely many positive solutions whose second
coordinate has all its prime divisors below a fixed bound. -/
namespace CunninghamChain.SmoothNeighbors
open Finset Pell
noncomputable section

/-- The valuation comparison proved by the Erdős 889 formalization. -/
def PellValuationBound : Prop := ∀ {D p n h : ℕ} (g : Pell.Solution₁ (D:ℤ)),
  p.Prime → 0<n → 0<h → 0<g.x → 0<g.y → p ∣ (g^h).y.natAbs →
  (g^n).y.natAbs.factorization p ≤ (n*(g^h).y.natAbs).factorization p

private theorem growth {D : ℕ} {g : Solution₁ (D:ℤ)} (hx : 1<g.x) (hy : 0<g.y) (n : ℕ) :
    (n:ℤ) ≤ (g^n).y ∧ (n:ℤ)*(n+1) ≤ 2*(g^n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pos := Solution₁.x_pow_pos (lt_trans (by decide) hx) n
    have y : 0≤(g^n).y := le_trans (Int.natCast_nonneg _) ih.1
    have first : 1≤(g^n).x*g.y := by exact Int.mul_pos pos hy
    have second : 2*(g^n).y≤(g^n).y*g.x := by
      have := mul_le_mul_of_nonneg_left (show 2≤g.x by omega) y
      simpa [mul_comm] using this
    rw [pow_succ,Solution₁.y_mul]
    push_cast
    constructor <;> nlinarith only [ih.1,ih.2,first,second]

/-- For a fixed positive Pell unit and prime bound, every smooth second
coordinate divides a fixed multiple of its exponent. -/
theorem linear_bound (valuation : PellValuationBound) (B : ℕ) {D : ℕ}
    (g : Solution₁ (D:ℤ)) (hx : 1<g.x) (hy : 0<g.y) :
    ∃ C : ℕ, 0<C ∧ ∀ n : ℕ, 0<n →
      (∀ p : ℕ, p.Prime → p ∣ (g^n).y.natAbs → p≤B) → (g^n).y.natAbs ∣ n*C := by
  classical
  let Y := fun n : ℕ => (g^n).y.natAbs
  have ypos {n : ℕ} (hn : 0<n) : 0<Y n := by
    have := (growth hx hy n).1
    exact Int.natAbs_pos.mpr (by omega)
  let hits := fun p : ℕ => ∃ h : ℕ, 0<h ∧ p ∣ Y h
  let sample := fun p : ℕ => if H : hits p then Y H.choose else 1
  have sample_pos (p : ℕ) : 0<sample p := by
    dsimp only [sample]; split
    · exact ypos (Exists.choose_spec ‹hits p›).1
    · decide
  let C := ∏ p ∈ range (B+1), sample p
  have cp : 0<C := Finset.prod_pos (fun p _ => sample_pos p)
  refine ⟨C,cp,?_⟩
  intro n hn smooth
  apply (Nat.factorization_le_iff_dvd (ypos hn).ne' (Nat.mul_pos hn cp).ne').mp
  intro p
  by_cases prime : p.Prime
  · by_cases dv : p ∣ Y n
    · have hit : hits p := ⟨n,hn,dv⟩
      have val := valuation g prime hn hit.choose_spec.1 (by omega) hy hit.choose_spec.2
      have mem : p∈range (B+1) := mem_range.mpr (by have := smooth p prime dv; omega)
      have ds : sample p ∣ C := dvd_prod_of_mem sample mem
      have sub := (Nat.factorization_le_iff_dvd (Nat.mul_pos hn (sample_pos p)).ne'
        (Nat.mul_pos hn cp).ne').mpr (Nat.mul_dvd_mul_left n ds) p
      dsimp only [sample] at sub
      rw [dif_pos hit] at sub
      exact val.trans sub
    · simpa only [Nat.factorization_eq_zero_of_not_dvd dv] using (Nat.zero_le ((n*C).factorization p))
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

theorem bounded_indices (valuation : PellValuationBound) (B : ℕ) {D : ℕ}
    (g : Solution₁ (D:ℤ)) (hx : 1<g.x) (hy : 0<g.y) :
    ∃ N : ℕ, ∀ n : ℕ, (∀ p : ℕ, p.Prime → p∣(g^n).y.natAbs → p≤B) → n≤N := by
  obtain ⟨C,cp,bound⟩ := linear_bound valuation B g hx hy
  refine ⟨2*C,?_⟩
  intro n H
  by_cases z : n=0
  · omega
  have hn : 0<n := Nat.pos_of_ne_zero z
  have up := Nat.le_of_dvd (Nat.mul_pos hn cp) (bound n hn H)
  have low := (growth hx hy n).2
  have nonneg : 0≤(g^n).y := (Int.natCast_nonneg n).trans (growth hx hy n).1
  have hi : (((g^n).y.natAbs:ℕ):ℤ)≤(n:ℤ)*C := by exact_mod_cast up
  rw [Int.natCast_natAbs,abs_of_nonneg nonneg] at hi
  have le : ((n:ℤ)+1)≤2*C := le_of_mul_le_mul_left (by nlinarith only [low,hi] :
    (n:ℤ)*(n+1)≤n*(2*C)) (by exact_mod_cast hn)
  omega

#print axioms linear_bound
#print axioms bounded_indices
end
end CunninghamChain.SmoothNeighbors
