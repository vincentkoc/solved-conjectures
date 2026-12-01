import ColossalPositiveMaximum
import Mathlib.Data.Nat.Factorization.Basic

/-! Consecutive prime-power increments of the divisor sum determine all maximizing exponents. -/

set_option pp.fullNames true

open Finset Real
open scoped ArithmeticFunction.sigma

namespace ColossallyAbundantNumber.PrimeTransitions

noncomputable def marginal (p j : ℕ) : ℝ := 1+1/((p:ℝ)*(σ 1 (p^j):ℝ))

private theorem sigma_step {p : ℕ} (hp : p.Prime) (j : ℕ) :
    σ 1 (p^(j+1))=p*σ 1 (p^j)+1 := by
  simp_rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  rw [sum_range_succ']
  simp only [pow_succ',←mul_sum,pow_zero]

theorem marginal_antitone {p : ℕ} (hp : p.Prime) : StrictAnti (marginal p) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  have ps : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have sig : 0 < (σ 1 (p^j):ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 (p^j) (pow_ne_zero j hp.ne_zero)
  have eqn := congrArg (fun z : ℕ => (z:ℝ)) (sigma_step hp j)
  push_cast at eqn
  unfold marginal
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt (by positivity)
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < (p:ℝ))
  rw [eqn]
  nlinarith [mul_pos (sub_pos.mpr ps) sig]

theorem weight_mul (ε : ℝ) {a b : ℕ} (cop : a.Coprime b) : weight ε (a*b)=weight ε a*weight ε b := by
  unfold weight
  rw [(ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime cop]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem weight_step {p : ℕ} (hp : p.Prime) (j : ℕ) (ε : ℝ) :
    weight ε (p^(j+1)) * (p:ℝ)^ε = weight ε (p^j)*marginal p j := by
  have pr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have sr : 0 < (σ 1 (p^j):ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 1 (p^j) (pow_ne_zero j hp.ne_zero)
  unfold weight marginal
  rw [sigma_step hp,pow_succ]
  push_cast
  rw [Real.mul_rpow (by positivity) pr.le,Real.rpow_add pr,Real.rpow_one]
  field_simp

/-- At every positive global maximizer each prime-power coordinate is a
maximizer of its own sequence of weights. -/
theorem local_maximum {ε : ℝ} {n p : ℕ} (hn : PositiveMaximum ε n) (hp : p.Prime) (j : ℕ) :
    weight ε (p^j) ≤ weight ε (p^(n.factorization p)) := by
  let u := n / p^(n.factorization p)
  have hu : 0<u := Nat.ordCompl_pos p hn.1.ne'
  have cop : p.Coprime u := Nat.coprime_ordCompl hp hn.1.ne'
  have eqn : p^(n.factorization p)*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have best := hn.2 (p^j*u) (mul_pos (pow_pos hp.pos _) hu)
  rw [weight_mul ε (cop.pow_left j),←eqn,weight_mul ε (cop.pow_left _)] at best
  exact (le_of_mul_le_mul_right best (weight_pos hu ε))

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.marginal_antitone
#print axioms ColossallyAbundantNumber.PrimeTransitions.weight_step
#print axioms ColossallyAbundantNumber.PrimeTransitions.local_maximum
