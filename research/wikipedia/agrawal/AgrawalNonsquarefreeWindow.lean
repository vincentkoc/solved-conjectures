import AgrawalRepeatedPrimePeriod
import Mathlib.Data.Nat.Squarefree

/-! Restrict the nonsquarefree input search in the two original Agrawal predicates. -/

open Polynomial
namespace AgrawalConjecture.HarmonicPeriods

/-- A repeated prime is at least ((r+1)^2+2)/2 as soon as the period exceeds one. -/
theorem factor_threshold {n r p : ℕ} [Fact p.Prime] (h : Passes n r) (hr : 2 ≤ r)
    (cop : n.Coprime r) (repeatP : p^2 ∣ n) : (r+1)^2+2 ≤ 2*p := by
  have pp := (Fact.out : p.Prime).two_le
  rcases (Fact.out : p.Prime).eq_two_or_odd with two | odd
  · subst p
    have := repeated_prime_bound h (by omega) cop repeatP
    nlinarith [Nat.mul_le_mul_left r (show 3 ≤ r+1 by omega)]
  · have := odd_prime_square_bound (Nat.odd_iff.mpr odd) h (by omega) cop repeatP
    omega

theorem nonsquarefree_window {n r : ℕ} (hn : 0<n) (hr : 2 ≤ r) (cop : n.Coprime r)
    (h : Passes n r) (ns : ¬Squarefree n) : ((r+1)^2+2)^2 ≤ 4*n := by
  rw [Nat.squarefree_iff_prime_squarefree] at ns
  push Not at ns
  obtain ⟨p,pr,dvd⟩ := ns
  have : Fact p.Prime := ⟨pr⟩
  rw [←pow_two] at dvd
  have lower := factor_threshold h hr cop dvd
  have sq := Nat.pow_le_pow_left lower 2
  have upper := Nat.le_of_dvd hn dvd
  calc ((r+1)^2+2)^2 ≤ (2*p)^2 := sq
    _ = 4*(p^2) := by ring
    _ ≤ 4*n := Nat.mul_le_mul_left 4 upper

/-- The literal pinned conjecture is equivalent to checking squarefree inputs and
the fourth-root window on the remaining composite inputs. -/
theorem original_iff_window : (type_of% @AgrawalConjecture.agrawal_conjecture) ↔
    ∀ n r : ℕ, 1<n → 2≤r → n.Coprime r →
      (Squarefree n ∨ ((r+1)^2+2)^2 ≤ 4*n) → Passes n r →
      n.Prime ∨ (n^2 : ZMod r)=1 := by
  constructor
  · intro all n r hn hr cop _ h
    exact all n r hn (by omega) cop h
  · intro limited n r hn hr cop
    dsimp only
    intro h
    by_cases one : r=1
    · subst r; exact Or.inr (Subsingleton.elim _ _)
    have r2 : 2≤r := by omega
    apply limited n r hn r2 cop _ h
    by_cases sq : Squarefree n
    · exact Or.inl sq
    · exact Or.inr (nonsquarefree_window (by omega) r2 cop h sq)

/-- The second polynomial test can be imposed on the same reduced range. -/
theorem popovych_iff_window :
    (type_of% @AgrawalConjecture.agrawal_conjecture.variants.popovych) ↔
    ∀ n r : ℕ, 1<n → 2≤r → n.Coprime r →
      (Squarefree n ∨ ((r+1)^2+2)^2 ≤ 4*n) → Passes n r →
      let x := (X : (ZMod n)[X])
      let I := Ideal.span ({x^r-1} : Set (ZMod n)[X])
      Ideal.Quotient.mk I ((x+2)^n) = Ideal.Quotient.mk I (x^n+2) →
      n.Prime ∨ (n^2 : ZMod r)=1 := by
  constructor
  · intro all n r hn hr cop _ h
    dsimp only
    intro h2
    exact all n r hn (by omega) cop h h2
  · intro limited n r hn hr cop
    dsimp only
    intro h h2
    by_cases one : r=1
    · subst r; exact Or.inr (Subsingleton.elim _ _)
    have r2 : 2≤r := by omega
    apply limited n r hn r2 cop _ h h2
    by_cases sq : Squarefree n
    · exact Or.inl sq
    · exact Or.inr (nonsquarefree_window (by omega) r2 cop h sq)

#print axioms AgrawalConjecture.HarmonicPeriods.factor_threshold
#print axioms AgrawalConjecture.HarmonicPeriods.nonsquarefree_window
#print axioms AgrawalConjecture.HarmonicPeriods.original_iff_window
#print axioms AgrawalConjecture.HarmonicPeriods.popovych_iff_window
end AgrawalConjecture.HarmonicPeriods
