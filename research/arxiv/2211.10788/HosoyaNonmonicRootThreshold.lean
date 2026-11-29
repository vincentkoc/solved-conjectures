import HosoyaPrimePowerQuadraticRoots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Ordinary local roots suffice in degree one, and also in degree two
when the leading coefficient is supported on one prime. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre
noncomputable section

def localRoots (P : ℤ[X]) : Prop := ∀ m : ℕ, 0<m → ∃ x : ℤ, (m:ℤ)∣P.eval x

theorem localRoots_of_prime {P : ℤ[X]} (h : PrimeIntersective P) : localRoots P := by
  intro m mp
  obtain ⟨x,_,dv⟩ := h m mp
  exact ⟨x,dv⟩

theorem linear_root_of_local {P : ℤ[X]} (low : P.natDegree ≤ 1) (h : localRoots P) :
    ∃ x : ℤ, P.eval x=0 := by
  obtain ⟨a,b,eq⟩ := exists_eq_X_add_C_of_natDegree_le_one low
  subst P
  by_cases zero : a=0
  · obtain ⟨x,hx⟩ := h (b.natAbs+1) (by omega)
    have d : (b.natAbs+1:ℕ)∣b.natAbs := Int.natCast_dvd.mp (by simpa [zero] using hx)
    refine ⟨0,?_⟩
    simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,zero_add]
    by_contra hb
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) d
    omega
  obtain ⟨x,hx⟩ := h a.natAbs (Int.natAbs_pos.mpr zero)
  have d : a∣a*x+b := Int.natAbs_dvd.mp (by simpa using hx)
  obtain ⟨t,ht⟩ := (dvd_add_right (dvd_mul_right a x)).mp d
  exact ⟨-t,by simp [ht]⟩

theorem quadratic_root_of_local {P : ℤ[X]} {a : ℕ} (lc : P.leadingCoeff=a)
    (power : IsPrimePow a) (low : P.natDegree ≤ 2) (h : localRoots P) : ∃ x : ℤ, P.eval x=0 := by
  by_cases one : P.natDegree ≤ 1
  · exact linear_root_of_local one h
  have deg : P.natDegree=2 := by omega
  have c : P.coeff 2=a := by simpa only [Polynomial.leadingCoeff,deg] using lc
  have val (x : ℤ) : P.eval x=(a:ℤ)*x^2 + P.coeff 1*x + P.coeff 0 := by
    have eq := P.as_sum_range_C_mul_X_pow
    rw [deg] at eq
    have res := congrArg (Polynomial.eval x) eq
    simpa [Finset.sum_range_succ,c,add_comm,add_left_comm,add_assoc] using res
  obtain ⟨p,e,hp,_,rfl⟩ := (isPrimePow_nat_iff a).mp power
  obtain ⟨x,hx⟩ := prime_power_quadratic hp e (P.coeff 1) (P.coeff 0)
    (fun m hm => by obtain ⟨x,hx⟩ := h m hm; exact ⟨x,val x ▸ hx⟩)
  exact ⟨x,(val x).trans hx⟩

#print axioms linear_root_of_local
#print axioms quadratic_root_of_local
end
end Arxiv.«2211.10788».LeadingCoefficient
