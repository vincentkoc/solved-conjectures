import HosoyaAffineFactorClearance
import HosoyaPolynomialLargeDivisors
import LucasFibonacciIsolatedDivisors

/-! An affine site on either Hosoya diagonal eventually exceeds every
fixed polynomial in the sampling parameter. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Filter Polynomial HosoyaAffineAlgebra

theorem eventually_eval_nonzero (P : ℤ[X]) (nz : P≠0) : ∀ᶠ n : ℕ in atTop,P.eval (n:ℤ)≠0 := by
  classical
  let roots := P.roots.toFinset
  filter_upwards [eventually_ge_atTop (roots.sup Int.natAbs+1)] with n hi
  intro zero
  have mem : (n:ℤ)∈roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr zero)
  have le := Finset.le_sup (f:=Int.natAbs) mem
  simp only [Int.natAbs_natCast] at le
  omega

theorem dominates_polynomial (u : AffineSite) (up : 0<u.step) (P : ℤ[X]) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, (P.eval (t:ℤ)).natAbs*C < u.value t := by
  obtain ⟨k,poly⟩ := PolynomialEscape.polynomial_size P
  let e := 2*k+1
  have faster : ∀ᶠ t : ℕ in atTop, (t:ℝ)^(2*e)/(2:ℝ)^t<1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt (2*e) (by norm_num : (1:ℝ)<2)).eventually_lt_const (by norm_num)
  filter_upwards [faster,eventually_ge_atTop (max 2 C)] with t fast large
  have tp : 2≤t := by omega
  have bound := poly (2*t) t (by omega) (by omega)
  have st : 2*t≤t^2 := by rw [pow_two];exact Nat.mul_le_mul_right t tp
  have sz : (P.eval (t:ℤ)).natAbs*C≤t^e := by
    calc
      _ ≤ (t^2)^k*t := Nat.mul_le_mul (bound.trans (Nat.pow_le_pow_left st k)) (by omega)
      _ = _ := by rw [←pow_mul];rfl
  have exp : t^(2*e)<2^t := by
    exact_mod_cast (by simpa using (div_lt_iff₀ (by positivity : (0:ℝ)<2^t)).mp fast : (t:ℝ)^(2*e)<2^t)
  have idx : t≤u.offset+u.step*t := by
    have := Nat.le_mul_of_pos_left t up;omega
  have grow := (Nat.pow_le_pow_right (by decide : 0<2) idx).trans (u.side.supportBounds.lower _)
  change 2^t≤(u.value t)^2 at grow
  have lt := exp.trans_le grow
  rw [Nat.mul_comm 2 e,pow_mul] at lt
  exact sz.trans_lt (by_contra fun nh => lt.not_ge (Nat.pow_le_pow_left (Nat.le_of_not_gt nh) 2))

#print axioms dominates_polynomial
end Arxiv.«2211.10788».HosoyaQuotients
