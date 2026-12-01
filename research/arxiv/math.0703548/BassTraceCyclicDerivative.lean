import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Tactic

/-! A cyclic additive trace kills the mixed coefficients of a prime power. -/

set_option pp.fullNames true

open Finset Polynomial
namespace Arxiv.«math.0703548».PrimeCycles

variable {S R : Type*} [Ring S] [CommRing R]

theorem coeff_cyclic (T : S →+ R) (cyc : ∀ a b, T (a*b) = T (b*a))
    (k : ℕ) (f g : S[X]) : T ((f*g).coeff k) = T ((g*f).coeff k) := by
  classical
  simp only [coeff_mul, map_sum]
  apply sum_nbij' Prod.swap Prod.swap
  · intro a ha
    simpa [Finset.mem_antidiagonal, add_comm] using ha
  · intro a ha
    simpa [Finset.mem_antidiagonal, add_comm] using ha
  · intro a _
    exact Prod.swap_swap a
  · intro a _
    exact Prod.swap_swap a
  · intro a _
    exact cyc _ _

theorem cyclic_derivative (T : S[X] →+ R) (cyc : ∀ a b, T (a*b) = T (b*a))
    (f : S[X]) (n m : ℕ) :
    T ((f^(n+1)).derivative * f^m) = (n+1) • T (f.derivative * f^(n+m)) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ f (n+1), derivative_mul, add_mul, map_add]
    have left : T ((f^(n+1)).derivative * f * f^m) =
        (n+1) • T (f.derivative * f^(n+(m+1))) := by
      rw [mul_assoc, ← pow_succ', ih]
    have right : T (f^(n+1) * f.derivative * f^m) = T (f.derivative * f^(n+1+m)) := by
      rw [mul_assoc, cyc (f^(n+1)) _, mul_assoc, ← pow_add, Nat.add_comm m (n+1)]
    rw [left,right,show n+(m+1)=n+1+m by omega]
    exact (succ_nsmul _ _).symm

theorem mixed_coeff_vanish {p : ℕ} [CharP R p] (hp : p.Prime)
    (T : S →+ R) (cyc : ∀ a b, T (a*b) = T (b*a)) (f : S[X]) {k : ℕ}
    (positive : 0 < k) (below : k < p) : T ((f^p).coeff k) = 0 := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  let L := T.comp (lcoeff S j).toAddMonoidHom
  have circle : ∀ a b, L (a*b) = L (b*a) := coeff_cyclic T cyc j
  obtain ⟨r,eq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have h := cyclic_derivative L circle f r 0
  change p = r+1 at eq
  rw [← eq] at h
  simp only [pow_zero, mul_one, nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul] at h
  change T ((f^p).derivative.coeff j) = 0 at h
  rw [coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul] at h
  have u : IsUnit ((j+1:ℕ):R) := (CharP.isUnit_natCast_iff hp).mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) below)
  exact u.mul_right_eq_zero.mp h

#print axioms Arxiv.«math.0703548».PrimeCycles.coeff_cyclic
#print axioms Arxiv.«math.0703548».PrimeCycles.cyclic_derivative
#print axioms Arxiv.«math.0703548».PrimeCycles.mixed_coeff_vanish
end Arxiv.«math.0703548».PrimeCycles
