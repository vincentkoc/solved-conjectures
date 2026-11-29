import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! All ten possible square gaps have a forbidden input residue at each
prime in the class one modulo 840. -/
namespace Green33OrderSieve

def eligible (p:ℕ) : Prop := p.Prime ∧ p≡1 [MOD 840]

theorem eligible_odd {p:ℕ} (h:eligible p) : Odd p := by
  exact Nat.odd_iff.mpr (h.2.of_dvd (by decide : 2∣840))

/-- A common splitting progression for the ten possible gaps. -/
theorem square_root {p j:ℕ} (h:eligible p) (low:1≤j) (high:j≤10) :
    ∃ a:ℕ,p∣a^2+j := by
  haveI : Fact p.Prime := ⟨h.1⟩
  have mod8 : p%8=1 := h.2.of_dvd (by decide : 8∣840)
  have mod4 : p%4=1 := h.2.of_dvd (by decide : 4∣840)
  have ne:p≠2 := by intro e;rw [e] at mod8;contradiction
  have minus:IsSquare (-1:ZMod p):=ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have two:IsSquare (2:ZMod p):=(ZMod.exists_sq_eq_two_iff ne).mpr (Or.inl mod8)
  have small (r:ℕ) [Fact r.Prime] (nr:r≠2) (dv:r∣840) : IsSquare (r:ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one mod4 nr).mpr
    have one:(p:ZMod r)=1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 r).mpr (h.2.of_dvd dv)
    rw [one];exact ⟨1,by simp⟩
  have three:IsSquare (3:ZMod p):=by exact_mod_cast small 3 (by decide) (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have five:IsSquare (5:ZMod p):=by exact_mod_cast small 5 (by decide) (by decide)
  have seven:IsSquare (7:ZMod p):=by exact_mod_cast small 7 (by decide) (by decide)
  have square:IsSquare (j:ZMod p) := by
    interval_cases j
    · simp
    · exact two
    · exact three
    · have z := two.mul two
      norm_num at z ⊢
      exact z
    · exact five
    · have z := two.mul three
      norm_num at z ⊢
      exact z
    · exact seven
    · have z := (two.mul two).mul two
      norm_num at z ⊢
      exact z
    · have z := three.mul three
      norm_num at z ⊢
      exact z
    · have z := two.mul five
      norm_num at z ⊢
      exact z
  obtain ⟨a,ha⟩:=minus.mul square
  refine ⟨a.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  change (-1:ZMod p)*(j:ZMod p)=a*a at ha
  rw [pow_two,←ha]
  ring

#print axioms eligible_odd
#print axioms square_root
end Green33OrderSieve
