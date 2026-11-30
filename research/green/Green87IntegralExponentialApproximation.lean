import Mathlib

/-! Specialize Zhao's polynomial approximation in the analytic part of
Lindemann–Weierstrass to finitely many positive integer arguments. -/

namespace Green87IntegralExponentialApproximation

open Filter Finset Polynomial LindemannWeierstrass
open scoped Nat

noncomputable def rootPolynomial (S : Finset ℕ) : ℤ[X] := ∏ i ∈ S, (X-C (i:ℤ))

theorem constant_ne {S : Finset ℕ} (pos : ∀ i∈S, 0 < i) : (rootPolynomial S).eval 0 ≠ 0 := by
  simp only [rootPolynomial,eval_prod,eval_sub,eval_X,eval_C,zero_sub]
  exact prod_ne_zero_iff.mpr (fun i hi => neg_ne_zero.mpr (by exact_mod_cast (pos i hi).ne'))

theorem root {S : Finset ℕ} (pos : ∀ i∈S, 0 < i) {i : ℕ} (hi : i∈S) :
    (i:ℂ) ∈ (rootPolynomial S).aroots ℂ := by
  apply mem_aroots.mpr
  refine ⟨fun h => constant_ne pos (by simp [h]),?_⟩
  simp only [rootPolynomial,map_prod,map_sub,aeval_X,aeval_C]
  apply prod_eq_zero hi
  simp

theorem approximate (S : Finset ℕ) (pos : ∀ i∈S, 0 < i) :
    ∃ c : ℝ, ∃ B : ℕ, ∀ p > B, p.Prime → ∃ n : ℤ, ¬(p:ℤ)∣n ∧ ∃ z : ℕ → ℤ,
      ∀ i∈S, ‖(n:ℂ)*Complex.exp (i:ℂ)-(p:ℂ)*(z i:ℂ)‖ ≤ c^p/((p-1)!:ℝ) := by
  obtain ⟨c,result⟩ := exp_polynomial_approx (rootPolynomial S) (constant_ne pos)
  refine ⟨c,((rootPolynomial S).eval 0).natAbs,?_⟩
  intro p hp pp
  obtain ⟨n,hn,f,_,h⟩ := result p hp pp
  refine ⟨n,hn,fun i => f.eval (i:ℤ),?_⟩
  intro i hi
  have evalInt : ((f.eval (i:ℤ):ℤ):ℂ)=aeval (i:ℂ) f := by
    simpa using (aeval_algebraMap_apply ℂ (i:ℤ) f).symm
  simpa only [zsmul_eq_mul,nsmul_eq_mul,←evalInt] using h (root pos hi)

theorem decays (a c : ℝ) : Tendsto (fun n : ℕ => a*c^(n+1)/(n.factorial:ℝ)) Filter.atTop (nhds 0) := by
  have h := (Real.summable_pow_div_factorial c).tendsto_atTop_zero.const_mul (a*c)
  rw [mul_zero] at h
  exact h.congr (fun n => by rw [pow_succ]; ring)

end Green87IntegralExponentialApproximation

#print axioms Green87IntegralExponentialApproximation.rootPolynomial
#print axioms Green87IntegralExponentialApproximation.constant_ne
#print axioms Green87IntegralExponentialApproximation.root
#print axioms Green87IntegralExponentialApproximation.approximate
#print axioms Green87IntegralExponentialApproximation.decays
