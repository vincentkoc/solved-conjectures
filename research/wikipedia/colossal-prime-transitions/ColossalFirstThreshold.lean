import ColossalPrimeCoordinates

/-! Thresholds at which a prime first appears in the maximizing product. -/

set_option pp.fullNames true

open Real

namespace ColossallyAbundantNumber.PrimeTransitions

noncomputable def first (p : ℕ) : ℝ := log (1+1/(p:ℝ))/log p

theorem marginal_zero (p : ℕ) : marginal p 0=1+1/(p:ℝ) := by simp [marginal]

theorem first_pos {p : ℕ} (hp : 1<p) : 0 < first p := by
  have pr : 1 < (p:ℝ) := by exact_mod_cast hp
  exact div_pos (log_pos (by linarith [one_div_pos.mpr (by linarith : 0<(p:ℝ))])) (log_pos pr)

theorem first_decreases {p q : ℕ} (hp : 1<p) (lt : p<q) : first q < first p := by
  have pr : 1 < (p:ℝ) := by exact_mod_cast hp
  have pq : (p:ℝ) < q := by exact_mod_cast lt
  have logp := log_pos pr
  have logq := log_pos (pr.trans pq)
  have pc : 0 < (p:ℝ) := by linarith
  have qc : 0 < (q:ℝ) := by linarith
  have num := log_lt_log (by positivity : 0 < 1+1/(q:ℝ))
    (show 1+1/(q:ℝ)<1+1/(p:ℝ) by linarith [one_div_lt_one_div_of_lt pc pq])
  unfold first
  exact (div_lt_div_of_pos_right num logq).trans_le (div_le_div_of_nonneg_left
    (log_nonneg (by linarith [one_div_pos.mpr pc])) logp (log_lt_log pc pq).le)

theorem prime_first_eq {p : ℕ} (hp : 1<p) : (p:ℝ)^(first p) = marginal p 0 := by
  have pr : 1 < (p:ℝ) := by exact_mod_cast hp
  have lp := log_pos pr
  rw [Real.rpow_def_of_pos (by linarith : 0 < (p:ℝ)),first,marginal_zero]
  rw [show Real.log (p:ℝ)*(Real.log (1+1/(p:ℝ))/Real.log p)=Real.log (1+1/(p:ℝ)) by field_simp]
  exact exp_log (by positivity)

/-- Two maxima with unequal exponents at one prime force a tie at the smaller exponent. -/
theorem unequal_exponents {ε : ℝ} {m n p : ℕ} (hm : PositiveMaximum ε m)
    (hn : PositiveMaximum ε n) (hp : p.Prime) (lt : m.factorization p<n.factorization p) :
    (p:ℝ)^ε=marginal p (m.factorization p) ∧ n.factorization p=m.factorization p+1 := by
  let r := m.factorization p
  let t := n.factorization p-1
  have e : n.factorization p=t+1 := by dsimp [t]; omega
  have rt : r ≤ t := by dsimp [r,t]; omega
  have pm := local_maximum hm hp (r+1)
  have pn := local_maximum hn hp t
  rw [e] at pn
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have rate := Real.rpow_pos_of_pos pp ε
  have lo := weight_step hp r ε
  have hi := weight_step hp t ε
  change weight ε (p^(r+1)) ≤ weight ε (p^r) at pm
  have w₁ := weight_pos (pow_pos hp.pos r) ε
  have w₂ := weight_pos (pow_pos hp.pos t) ε
  have left : marginal p r ≤ (p:ℝ)^ε := by
    apply le_of_mul_le_mul_left _ w₁
    rw [←lo]
    exact mul_le_mul_of_nonneg_right pm rate.le
  have right : (p:ℝ)^ε ≤ marginal p t := by
    apply le_of_mul_le_mul_left _ w₂
    rw [←hi]
    exact mul_le_mul_of_nonneg_right pn rate.le
  have equal : r=t := by
    by_contra h
    exact (not_lt_of_ge (left.trans right)) (marginal_antitone hp (lt_of_le_of_ne rt h))
  refine ⟨?_,?_⟩
  · change (p:ℝ)^ε=marginal p r
    rw [←equal] at right
    exact right.antisymm left
  · change n.factorization p=r+1
    omega

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.first_decreases
#print axioms ColossallyAbundantNumber.PrimeTransitions.unequal_exponents
