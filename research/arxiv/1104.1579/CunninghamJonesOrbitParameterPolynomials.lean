import CunninghamJonesFourthOrderOrbits
import Mathlib.Analysis.Polynomial.Basic

/-! Polynomial obstruction for integer parameters in the fourth-order Jones orbits. -/
namespace CunninghamChain.JonesShiftedFour
open Polynomial

/-- Both boundary recurrences are obtained by specializing this polynomial at the orbit parameter. -/
noncomputable def orbitPolynomial (b : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X+C b
  | n+2 => X*orbitPolynomial b (n+1)+orbitPolynomial b n

private theorem polynomial_shape (b : ℤ) (n : ℕ) :
    (orbitPolynomial b n).Monic ∧ (orbitPolynomial b n).natDegree=n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [orbitPolynomial]
  | one => exact ⟨monic_X_add_C _,natDegree_X_add_C _⟩
  | more n lo hi =>
    have m := monic_X.mul hi.1
    have deg : (X*orbitPolynomial b (n+1)).natDegree=n+2 := by
      rw [monic_X.natDegree_mul hi.1,natDegree_X,hi.2]; omega
    have lt : (orbitPolynomial b n).degree < (X*orbitPolynomial b (n+1)).degree := by
      rw [degree_eq_natDegree lo.1.ne_zero,degree_eq_natDegree m.ne_zero,lo.2,deg]
      exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0<2)
    exact ⟨m.add_of_left lt,(natDegree_add_eq_left_of_degree_lt lt).trans deg⟩

private theorem at_zero (b : ℤ) (r : ℕ) :
    (orbitPolynomial b (2*r+1)).eval 0=b := by
  induction r with
  | zero => simp [orbitPolynomial]
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+2 by omega,orbitPolynomial]
    simpa using ih

private theorem plus_endpoint (r : ℕ) :
    (orbitPolynomial 1 (2*r+3)).eval (-1)<0 ∧ 0<(orbitPolynomial 1 (2*r+4)).eval (-1) := by
  induction r with
  | zero => norm_num [orbitPolynomial]
  | succ r ih =>
    have a : (orbitPolynomial 1 (2*r+5)).eval (-1) < 0 := by
      rw [show 2*r+5=(2*r+3)+2 by omega,orbitPolynomial]
      simp only [eval_add,eval_mul,eval_X]; linarith
    refine ⟨by simpa only [Nat.mul_succ] using a,?_⟩
    rw [show 2*(r+1)+4=(2*r+4)+2 by omega,orbitPolynomial]
    simp only [eval_add,eval_mul,eval_X]; linarith

private theorem minus_endpoint (r : ℕ) :
    0<(orbitPolynomial (-1) (2*r+3)).eval 1 ∧ 0<(orbitPolynomial (-1) (2*r+4)).eval 1 := by
  induction r with
  | zero => norm_num [orbitPolynomial]
  | succ r ih =>
    have a : 0<(orbitPolynomial (-1) (2*r+5)).eval 1 := by
      rw [show 2*r+5=(2*r+3)+2 by omega,orbitPolynomial]
      simp only [eval_add,eval_mul,eval_X]; linarith
    refine ⟨by simpa only [Nat.mul_succ] using a,?_⟩
    rw [show 2*(r+1)+4=(2*r+4)+2 by omega,orbitPolynomial]
    simp only [eval_add,eval_mul,eval_X]; linarith

/-- Each odd orbit polynomial of index at least three has a real root of magnitude below one. -/
theorem orbit_interior_root {b : ℤ} (sgn : b=1 ∨ b= -1) (r : ℕ) :
    ∃ x : ℝ, |x|<1 ∧ ((orbitPolynomial b (2*r+3)).map (Int.castRingHom ℝ)).IsRoot x := by
  let P := orbitPolynomial b (2*r+3)
  let Q := P.map (Int.castRingHom ℝ)
  have atInt (z : ℤ) : Q.eval (z:ℝ)=((P.eval z:ℤ):ℝ) := by
    exact eval_map_apply (p:=P) (Int.castRingHom ℝ) z
  have z : Q.eval 0=(b:ℝ) := by
    simpa [P,show 2*r+3=2*(r+1)+1 by omega,at_zero] using atInt 0
  rcases sgn with h|h
  · subst b
    have Z := atInt (-1)
    have E := plus_endpoint r
    have neg : Q.eval (-1)<0 := by
      simp only [Int.cast_neg,Int.cast_one] at Z
      rw [Z]; exact_mod_cast E.1
    obtain ⟨x,hx,root⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0)
      Q.continuous.continuousOn (show 0∈Set.Ioo (Q.eval (-1)) (Q.eval 0) from ⟨neg,by simp [z]⟩)
    exact ⟨x,abs_lt.mpr ⟨hx.1,lt_trans hx.2 zero_lt_one⟩,root⟩
  · subst b
    have Z := atInt 1
    have E := minus_endpoint r
    have pos : 0<Q.eval 1 := by
      simp only [Int.cast_one] at Z
      rw [Z]; exact_mod_cast E.1
    obtain ⟨x,hx,root⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1)
      Q.continuous.continuousOn (show 0∈Set.Ioo (Q.eval 0) (Q.eval 1) from ⟨by simp [z],pos⟩)
    exact ⟨x,abs_lt.mpr ⟨by linarith [hx.1],hx.2⟩,root⟩

/-- A fixed odd-index orbit coordinate of depth at least three can divide a fixed
power difference for only finitely many integer parameters. -/
theorem finite_orbit_power_parameters {b : ℤ} (sgn : b=1 ∨ b= -1) (r d : ℕ) (hd : 0<d) :
    {x : ℤ | (orbitPolynomial b (2*r+3)).eval x ∣ x^d-1}.Finite := by
  by_contra h
  have div := dvd_of_infinite_eval_dvd_eval (polynomial_shape b (2*r+3)).1
    (P:=X^d-1) (by simpa using h)
  obtain ⟨x,hx,root⟩ := orbit_interior_root sgn r
  have bad := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd (Int.castRingHom ℝ) div) root
  have eq : x^d=1 := by simpa [sub_eq_zero] using bad
  have strict : |x|^d < 1 := pow_lt_one₀ (abs_nonneg _) hx hd.ne'
  rw [←abs_pow,eq,abs_one] at strict
  exact (lt_irrefl _ strict)

#print axioms orbit_interior_root
#print axioms finite_orbit_power_parameters
end CunninghamChain.JonesShiftedFour
