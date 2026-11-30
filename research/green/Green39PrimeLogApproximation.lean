import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A prime whose logarithm approaches any prescribed growing real height -/

open Filter Topology Real Finset Nat Chebyshev

namespace Green39PrimeLogApproximation

def ThetaLimit : Prop := Tendsto (fun x : ℝ => theta x/x) atTop (𝓝 1)

theorem prime_between {x y : ℝ} (xy : x ≤ y) (more : theta x < theta y) :
    ∃ p : ℕ,p.Prime ∧ x < p ∧ (p:ℝ) ≤ y := by
  by_contra! bad
  have eq : primesLE ⌊x⌋₊=primesLE ⌊y⌋₊ := by
    ext p
    rw [mem_primesLE,mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.trans (Nat.floor_mono xy),h.2⟩
    · intro h
      have yp : (p:ℝ) ≤ y := (Nat.le_floor_iff (by
        by_contra! neg
        have floor : ⌊y⌋₊=0 := Nat.floor_of_nonpos neg.le
        have := h.2.pos
        omega)).mp h.1
      have px : (p:ℝ) ≤ x := by
        by_contra! diff
        exact (not_lt_of_ge yp) (bad p h.2 diff)
      exact ⟨Nat.le_floor px,h.2⟩
  rw [theta_eq_theta_coe_floor x,theta_eq_theta_coe_floor y,theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,eq] at more
  exact lt_irrefl _ more

theorem dense (pnt : ThetaLimit) {b : ℝ} (big : 1 < b) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,p.Prime ∧ x < p ∧ (p:ℝ) ≤ b*x := by
  have bp := zero_lt_one.trans big
  have large := (pnt.comp (tendsto_id.const_mul_atTop bp)).const_mul b
  simp only [mul_one] at large
  have gap := (tendsto_const_nhds.sub (pnt.sub large) : Tendsto (fun x : ℝ => 0-(theta x/x-b*(theta (b*x)/(b*x)))) atTop (𝓝 (0-(1-b))))
  filter_upwards [eventually_gt_atTop (0:ℝ),gap.eventually_const_lt (by linarith : 0 < 0-(1-b))] with x xp good
  apply prime_between (by nlinarith only [mul_lt_mul_of_pos_right big xp])
  field_simp [bp.ne',xp.ne'] at good
  rw [mul_comm b x]
  linarith

noncomputable def nextPrime (x : ℝ) : ℕ :=
  Nat.find (show ∃ p : ℕ,p.Prime ∧ x < (p:ℝ) from by
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (⌈x⌉₊+1)
    exact ⟨p,pr,(Nat.le_ceil x).trans_lt (by exact_mod_cast (show ⌈x⌉₊ < p by omega))⟩)

theorem prime_spec (x : ℝ) : (nextPrime x).Prime ∧ x < (nextPrime x:ℝ) := by
  unfold nextPrime
  exact Nat.find_spec (p:=fun p : ℕ => p.Prime ∧ x < (p:ℝ)) _

theorem log_error (pnt : ThetaLimit) :
    Tendsto (fun x : ℝ => Real.log (nextPrime (exp x):ℝ)-x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have large := (tendsto_exp_atTop.eventually (dense pnt (b:=exp (ε/2)) (one_lt_exp_iff.mpr (half_pos ep))))
  filter_upwards [large] with x ⟨p,pr,lo,hi⟩
  have minimal : nextPrime (exp x) ≤ p := by
    unfold nextPrime
    exact Nat.find_min' _ ⟨pr,lo⟩
  have lower := (strictMonoOn_log (exp_pos x) ((exp_pos x).trans (prime_spec _).2) (prime_spec _).2)
  have pos : (0:ℝ) < nextPrime (exp x) := (exp_pos x).trans (prime_spec _).2
  have cap : (nextPrime (exp x):ℝ) ≤ exp (ε/2)*exp x := (by exact_mod_cast minimal : (nextPrime (exp x):ℝ) ≤ p).trans hi
  have upper := log_le_log pos cap
  rw [←exp_add,log_exp] at upper
  rw [log_exp] at lower
  rw [Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr lower)]
  linarith

#print axioms prime_between
#print axioms dense
#print axioms prime_spec
#print axioms log_error

end Green39PrimeLogApproximation
