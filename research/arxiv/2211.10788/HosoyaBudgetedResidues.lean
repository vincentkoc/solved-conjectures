import HosoyaPrimePolynomialRoots
import HosoyaAlmostPrimeParameters

/-! Splitting a bounded-factor parameter into a divisor of the constant
coefficient and a unit modulo the chosen test modulus. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial ArithmeticFunction PrimeFibre
open scoped ArithmeticFunction.Omega

theorem proper_divisor_budget {a n : ℕ} (nz : n≠0) (div : a∣n) (lt : a<n) : Ω a<Ω n := by
  obtain ⟨b,rfl⟩ := div
  have ap := left_ne_zero_of_mul nz
  have bp := right_ne_zero_of_mul nz
  have big : 1<b := by
    by_contra! le
    have eq : b=1 := by omega
    simp [eq] at lt
  rw [cardFactors_mul ap bp]
  have := cardFactors_pos_iff_one_lt.mpr big
  omega

noncomputable def scale (g : ℤ[X]) (d : ℕ) : ℤ[X] := g.comp (C (d:ℤ)*X)

theorem eval_scale (g : ℤ[X]) (d : ℕ) (x : ℤ) : (scale g d).eval x = g.eval (d*x) := by
  simp [scale,eval_comp]

theorem split_parameter (g : ℤ[X]) (c : g.eval 0 ≠ 0) {k n m : ℕ}
    (many : (g.eval 0).natAbs<n) (budget : Nat.IsAlmostPrime k n)
    (hit : ((m*(g.eval 0).natAbs:ℕ):ℤ) ∣ g.eval (n:ℤ)) :
    ∃ d ∈ (g.eval 0).natAbs.divisors, Ω d<k ∧ UnitRoot (scale g d) m := by
  let t := (g.eval 0).natAbs
  let d := n.gcd (m*t)
  have tpos : 0<t := Int.natAbs_pos.mpr c
  have dn : d∣n := Nat.gcd_dvd_left ..
  have dm : d∣m*t := Nat.gcd_dvd_right ..
  have dp : 0<d := Nat.pos_of_dvd_of_pos dn (Nat.pos_of_ne_zero budget.1)
  have cl : (n:ℤ) ≡ 0 [ZMOD d] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast dn)
  have dh := (polynomial_congr g cl).symm.trans (Int.modEq_zero_iff_dvd.mpr
    ((by exact_mod_cast dm : (d:ℤ) ∣ ((m*t:ℕ):ℤ)).trans hit))
  have dt : d∣t := Int.ofNat_dvd_left.mp (Int.modEq_zero_iff_dvd.mp dh)
  have eq := Nat.div_mul_cancel dn
  have unit : (n/d).Coprime m := by
    by_contra no
    obtain ⟨q,qp,q1,q2⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have left : q*d ∣ n := by simpa only [eq] using (Nat.mul_dvd_mul q1 (dvd_refl d))
    have right : q*d ∣ m*t := Nat.mul_dvd_mul q2 dt
    have le := Nat.le_of_dvd dp (Nat.dvd_gcd left right : q*d∣d)
    have lower := Nat.mul_le_mul_right d qp.two_le
    omega
  refine ⟨d,Nat.mem_divisors.mpr ⟨dt,tpos.ne'⟩,(proper_divisor_budget budget.1 dn
    ((Nat.le_of_dvd tpos dt).trans_lt many)).trans_eq budget.2,↑(n/d),unit.isCoprime,?_⟩
  rw [eval_scale,←Nat.cast_mul,Nat.mul_comm,eq]
  exact (by exact_mod_cast Nat.dvd_mul_right m t : (m:ℤ)∣((m*t:ℕ):ℤ)).trans hit

#print axioms proper_divisor_budget
#print axioms split_parameter
end Arxiv.«2211.10788».FactorBudget
