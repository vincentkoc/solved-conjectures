import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-! Arithmetic of sums of two natural squares in one residue class. -/

namespace Arxiv.«2211.10788».SquareSumIndices

def NormSum (n : ℕ) : Prop := ∃ x y : ℕ, n=x^2+y^2

theorem parity_criterion (n : ℕ) : NormSum n ↔
    ∀ p : ℕ, p.Prime → p%4=3 → Even (n.factorization p) := by
  rw [NormSum,Nat.eq_sq_add_sq_iff]
  constructor
  · intro all p hp three
    by_cases mem : p∈n.primeFactors
    · simpa only [Nat.factorization_def n hp] using all p mem three
    · have z : n.factorization p=0 := Finsupp.notMem_support_iff.mp mem
      simp [z]
  · intro all p mem three
    simpa only [←Nat.factorization_def n (Nat.prime_of_mem_primeFactors mem)] using all p (Nat.prime_of_mem_primeFactors mem) three

/-- Split a represented product at its common content. Both the bounded carrier
and the remaining coprime part are again sums of two squares. -/
theorem split_content {g w : ℕ} (gp : 0<g) (wp : 0<w) (norm : NormSum (g*w)) :
    NormSum (g*g.gcd w) ∧ NormSum (w/g.gcd w) := by
  have vals (p) (hp : Nat.Prime p) (three : p%4=3) : Even (g.factorization p+w.factorization p) := by
    simpa only [Nat.factorization_mul gp.ne' wp.ne',Finsupp.add_apply] using (parity_criterion _).mp norm p hp three
  have gcdval (p : ℕ) : (g.gcd w).factorization p=min (g.factorization p) (w.factorization p) := by
    rw [Nat.factorization_gcd gp.ne' wp.ne',Finsupp.inf_apply]
  have cp := Nat.gcd_pos_of_pos_left w gp
  constructor
  · apply (parity_criterion _).mpr
    intro p hp three
    rw [Nat.factorization_mul gp.ne' cp.ne',Finsupp.add_apply,gcdval]
    have h := (Nat.even_iff.mp (vals p hp three))
    apply Nat.even_iff.mpr
    omega
  · apply (parity_criterion _).mpr
    intro p hp three
    rw [Nat.factorization_div (Nat.gcd_dvd_right g w),Finsupp.tsub_apply,gcdval]
    have h := Nat.even_iff.mp (vals p hp three)
    apply Nat.even_iff.mpr
    omega

private theorem square_four (x : ℕ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

theorem norm_four {n : ℕ} (norm : NormSum n) (odd : ¬2∣n) : n ≡ 1 [MOD 4] := by
  obtain ⟨x,y,rfl⟩ := norm
  rcases square_four x with hx|hx <;> rcases square_four y with hy|hy <;>
    have rem := Nat.add_mod (x^2) (y^2) 4 <;> change (x^2+y^2)%4=1 <;> omega

theorem norm_compatible {c v : ℕ} (norm : NormSum c) (cop : c.Coprime v) :
    c ≡ 1 [MOD v.gcd 4] := by
  by_cases even : 2∣v
  · have odd : ¬2∣c := fun e => Nat.prime_two.not_dvd_one
      (cop.gcd_eq_one ▸ Nat.dvd_gcd e even)
    exact (norm_four norm odd).of_dvd (Nat.gcd_dvd_right v 4)
  · have unit := (Nat.prime_two.coprime_iff_not_dvd.mpr even).symm.pow_right 2
    change v.Coprime 4 at unit
    rw [unit.gcd_eq_one]
    exact Nat.modEq_one

#print axioms parity_criterion
#print axioms split_content
#print axioms norm_four
#print axioms norm_compatible

end Arxiv.«2211.10788».SquareSumIndices
