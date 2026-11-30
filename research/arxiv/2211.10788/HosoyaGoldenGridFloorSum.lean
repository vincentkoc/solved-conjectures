import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Integer quotient sums and the exact count on a translated equally spaced grid. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

theorem consecutive_quotient_sum {q : ℕ} (qp : 0<q) (a : ℤ) :
    ∑ j∈range q,(a+(j:ℤ))/(q:ℤ)=a := by
  let S (n : ℤ) := ∑ j∈range q,(n+(j:ℤ))/(q:ℤ)
  have inc (n : ℤ) : S (n+1)=S n+1 := by
    let f (j : ℕ) := (n+(j:ℤ))/(q:ℤ)
    have h := sum_range_succ' f q
    rw [sum_range_succ] at h
    have shift (i : ℕ) : f (i+1)=(n+1+(i:ℤ))/(q:ℤ) := by
      dsimp [f];ring_nf
    simp_rw [shift] at h
    change S n+f q=S (n+1)+f 0 at h
    have edge : f q=f 0+1 := by
      dsimp [f]
      simp [Int.add_ediv_of_dvd_right (dvd_refl (q:ℤ)),Int.ediv_self (by exact_mod_cast qp.ne' : (q:ℤ)≠0)]
    omega
  change S a=a
  induction a using Int.induction_on with
  | zero =>
    apply sum_eq_zero
    intro j hj
    simp only [zero_add]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast mem_range.mp hj)
  | succ n ih => simpa [ih] using inc (n:ℤ)
  | pred n ih =>
    have eq : (-(n:ℤ)-1)+1= -(n:ℤ) := by ring
    have h' := inc ((-(n:ℤ)-1))
    rw [eq] at h'
    omega

theorem equally_spaced_floor_sum {q : ℕ} (qp : 0<q) (z : ℝ) :
    ∑ j∈range q,⌊z+(j:ℝ)/q⌋=⌊(q:ℝ)*z⌋ := by
  have nonzero : (q:ℝ)≠0 := by exact_mod_cast qp.ne'
  have term (j : ℕ) : ⌊z+(j:ℝ)/q⌋=(⌊(q:ℝ)*z⌋+(j:ℤ))/(q:ℤ) := by
    rw [show z+(j:ℝ)/q=((q:ℝ)*z+j)/q by field_simp,
      Int.floor_div_natCast,Int.floor_add_natCast]
  simpa only [term] using consecutive_quotient_sum qp ⌊(q:ℝ)*z⌋

#print axioms consecutive_quotient_sum
#print axioms equally_spaced_floor_sum
end Arxiv.«2211.10788».PrimeRotation
