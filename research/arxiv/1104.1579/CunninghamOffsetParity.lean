import CunninghamOffsetShortMinimum

/-! Only the initial sites can contribute a factor of two. -/
namespace CunninghamChain.ShiftedDivisor
open Finset PairedFixedDivisor

private theorem odd_after_first (b : Bool) {x : ℕ} (xp : 0<x) (i : ℕ) :
    ¬2∣(if b then firstKindTerm x (i+1) else secondKindTerm x (i+1)) := by
  rw [←ZMod.natCast_eq_zero_iff]
  cases b <;> simp [first_mod,second_mod xp,pow_succ,show (2:ZMod 2)=0 by decide]

theorem branch_two (b : Bool) {x : ℕ} (xp : 0<x) (k : ℕ) :
    (branch b (k+1) x).factorization 2=x.factorization 2 := by
  induction k with
  | zero => cases b <;> simp [branch,firstKindTerm,secondKindTerm]
  | succ k ih =>
    have pos : 0<(if b then firstKindTerm x (k+1) else secondKindTerm x (k+1)) := by
      cases b
      · exact (site_positive xp _).2
      · exact (site_positive xp _).1
    rw [branch,prod_range_succ]
    change (branch b (k+1) x * _).factorization 2 = _
    rw [Nat.factorization_mul (branch_pos b (k+1) xp).ne' pos.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (odd_after_first b xp k),Nat.add_zero]
    exact ih

theorem two_minimum_odd {h : ℕ} (odd : ¬2∣h) (k : ℕ) : minimumAt h (k+1) 2 1 := by
  have val (x : ℕ) (xp : 0<x) : (paired h (k+1) x).factorization 2=
      (x+h).factorization 2+x.factorization 2 := by
    rw [product_valuation xp,branch_two true (by omega),branch_two false xp]
  let x := 3*h+2
  have xp : 0<x := by dsimp [x];omega
  have notx : ¬2∣x := by dsimp [x];omega
  have even : 2∣x+h := by dsimp [x];omega
  have four : ¬4∣x+h := by dsimp [x];omega
  have pos : 0<x+h := by omega
  have one : 1≤(x+h).factorization 2 := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mp
    simpa using even
  have two : ¬2≤(x+h).factorization 2 := by
    intro z
    exact four ((Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr z)
  refine ⟨⟨x,xp,(Nat.prime_two.coprime_iff_not_dvd.mpr notx).symm,?_⟩,?_⟩
  · rw [val x xp,Nat.factorization_eq_zero_of_not_dvd notx];omega
  · intro t tp
    rw [val t tp]
    have bound (a : ℕ) (ap : 0<a) (dv : 2∣a) : 1≤a.factorization 2 := by
      apply (Nat.prime_two.pow_dvd_iff_le_factorization ap.ne').mp
      simpa using dv
    rcases (show 2∣t+h ∨ 2∣t by omega) with ez|ez
    · exact (bound _ (by omega) ez).trans (Nat.le_add_right ..)
    · exact (bound _ tp ez).trans (Nat.le_add_left ..)

#print axioms branch_two
#print axioms two_minimum_odd
end CunninghamChain.ShiftedDivisor
