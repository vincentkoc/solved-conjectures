import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib

/-! All signed gaps in a fixed finite range split in one prime progression. -/
namespace Green33AbelianDefect
def splitMod (H:ℕ):ℕ:=8*(H+2).factorial

theorem bounded_roots {H p:ℕ} (prime:p.Prime) (red:p≡1 [MOD splitMod H]) :
    ∀ j≤H+2,IsSquare ((j:ZMod p)-2) := by
  haveI:Fact p.Prime:=⟨prime⟩
  have eight:8∣splitMod H:=dvd_mul_right ..
  have mod8:p%8=1:=red.of_dvd eight
  have mod4:p%4=1:=red.of_dvd ((by decide : 4∣8).trans eight)
  have ne:p≠2 := by intro eq;rw [eq] at mod8;contradiction
  have minus:IsSquare (-1:ZMod p):=ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have two:IsSquare (2:ZMod p):=(ZMod.exists_sq_eq_two_iff ne).mpr (Or.inl mod8)
  have primeCase (r:ℕ) (pr:r.Prime) (le:r≤H+2) : IsSquare (r:ZMod p) := by
    by_cases eq:r=2
    · subst r;exact_mod_cast two
    haveI : Fact r.Prime := ⟨pr⟩
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one mod4 eq).mpr
    have dv:r∣splitMod H := (Nat.dvd_factorial pr.pos le).trans (dvd_mul_left ..)
    have one:(p:ZMod r)=1 := by simpa only [Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff p 1 r).mpr (red.of_dvd dv)
    rw [one];exact ⟨1,by simp⟩
  have square (a:ℕ):a≤H+2 → IsSquare (a:ZMod p) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro lim
      rcases le_or_gt a 1 with small|big
      · interval_cases a <;> simp
      by_cases pr:a.Prime
      · exact primeCase a pr lim
      obtain ⟨b,c,bsmall,csmall,eq⟩:=(Nat.not_prime_iff_exists_mul_eq big).mp pr
      rw [←eq,Nat.cast_mul]
      exact (ih b bsmall (bsmall.le.trans lim)).mul (ih c csmall (csmall.le.trans lim))
  intro j limit
  rcases j with _|j
  · simpa using minus.mul two
  rcases j with _|j
  · convert minus using 1 <;> push_cast <;> ring
  · push_cast
    convert square j (by omega) using 1 <;> ring
#print axioms bounded_roots
end Green33AbelianDefect
