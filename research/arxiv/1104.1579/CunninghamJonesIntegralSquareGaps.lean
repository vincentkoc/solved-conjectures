import Mathlib

/-! Discreteness of integral squares excludes an entire tail of near-square polynomial values. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Filter
open scoped Topology

theorem square_gap_rigid (a b : ℤ) (close : |a^2-b^2| < |b|) : a^2=b^2 := by
  have sqA : |a|^2=a^2 := sq_abs a
  have sqB : |b|^2=b^2 := sq_abs b
  rcases lt_trichotomy |a| |b| with h | h | h
  · have d : 0 ≤ |b|-|a|-1 := by omega
    have low := neg_le_abs (a^2-b^2)
    nlinarith [mul_nonneg d (add_nonneg (abs_nonneg a) (abs_nonneg b)), abs_nonneg a]
  · nlinarith [congrArg (fun z : ℤ => z^2) h]
  · have d : 0 ≤ |a|-|b|-1 := by omega
    have high := le_abs_self (a^2-b^2)
    nlinarith [mul_nonneg d (add_nonneg (abs_nonneg a) (abs_nonneg b)), abs_nonneg a]

theorem common_denominator (q : ℚ[X]) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, ∃ v : ℤ, (v:ℚ)=D*q.eval (n:ℚ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,ap,ha⟩ := hp
    obtain ⟨B,bp,hb⟩ := hq
    refine ⟨A*B,mul_pos ap bp,fun n => ?_⟩
    obtain ⟨u,hu⟩ := ha n
    obtain ⟨v,hv⟩ := hb n
    refine ⟨B*u+A*v,?_⟩
    push_cast
    rw [hu,hv,eval_add]
    ring
  | monomial k a =>
    refine ⟨a.den,by exact_mod_cast a.den_pos,fun n => ⟨a.num*(n:ℤ)^k,?_⟩⟩
    have clear : (a.num:ℚ) = a*a.den := (div_eq_iff (by exact_mod_cast a.den_ne_zero)).mp a.num_div_den
    push_cast
    rw [eval_monomial,clear]
    ring

theorem eventually_avoids_integer_squares {p q : ℚ[X]} (rn : p-q^2 ≠ 0)
    (deg : (p-q^2).natDegree < q.natDegree) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℤ, p.eval (n:ℚ) ≠ (y:ℚ)^2 := by
  obtain ⟨D,dpos,clear⟩ := common_denominator q
  have dn : (D:ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
  let A := C ((D:ℚ)^2)*(p-q^2)
  let B := C (D:ℚ)*q
  have an : A ≠ 0 := mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ dn)) rn
  have qn : q ≠ 0 := by intro z;simp [z] at deg
  have bn : B ≠ 0 := mul_ne_zero (C_ne_zero.mpr dn) qn
  have degrees : A.degree < B.degree := degree_lt_degree (by
    change (C ((D:ℚ)^2)*(p-q^2)).natDegree < (C (D:ℚ)*q).natDegree
    rwa [natDegree_C_mul (pow_ne_zero _ dn),natDegree_C_mul dn])
  have lim := (A.div_tendsto_atTop_zero_of_degree_lt B degrees).abs
  have cast := tendsto_natCast_atTop_atTop (R:=ℚ)
  filter_upwards [cast.eventually (lim.eventually (gt_mem_nhds (show |(0:ℚ)| < 1 by decide))),
    cast.eventually (A.eventually_atTop_not_isRoot an),cast.eventually (B.eventually_atTop_not_isRoot bn)]
    with n cap nz nb
  intro y eq
  obtain ⟨v,hv⟩ := clear n
  have aval : A.eval (n:ℚ) = (((D*y)^2-v^2:ℤ):ℚ) := by
    simp only [A,eval_mul,eval_C,eval_sub,eval_pow,Int.cast_sub,Int.cast_pow,Int.cast_mul,eq,hv]
    ring
  have bval : B.eval (n:ℚ) = (v:ℚ) := by simpa only [B,eval_mul,eval_C] using hv.symm
  change |A.eval (n:ℚ)/B.eval (n:ℚ)| < 1 at cap
  rw [abs_div,div_lt_iff₀ (abs_pos.mpr nb),one_mul,aval,bval] at cap
  have same := square_gap_rigid (D*y) v (by exact_mod_cast cap)
  apply nz
  change A.eval (n:ℚ)=0
  rw [aval,same]
  simp

#print axioms square_gap_rigid
#print axioms eventually_avoids_integer_squares
end CunninghamChain.JonesQuadraticShifts
