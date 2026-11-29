import Green33OddPolynomialBudgets
import Green33GrowingPrimeWindows

/-! The affine case completes the obstruction in every odd degree. -/
namespace Green33PolynomialCurvature
open Finset Filter Polynomial Green33PolynomialBudgets Green33AbelianDefect Green33UniformSizeWindows
open scoped Classical Topology

/-- Positive-integer affine pullbacks preserve zero upper Banach density.
The interval start in the hypothesis is allowed to vary with its length. -/
theorem affine_density {E:ℕ→ℕ→Prop} {H:ℕ} (rare:zeroDensity E H) (a c:ℕ) (ap:0<a) :
    zeroDensity (fun h n=>E h (a*n+c)) H := by
  intro b
  let start (W:ℕ):=a*b (W/a)+c
  have grows:Tendsto (fun V:ℕ=>a*V) atTop atTop:=
    tendsto_atTop_mono (fun V=>by simpa using Nat.mul_le_mul_right V ap) tendsto_id
  have lim:=((rare start).comp grows).const_mul (a:ℝ)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ lim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with V vp
  have eq:start (a*V)=a*b V+c:=by simp [start,ap]
  have bound:hitCount (fun h n=>E h (a*n+c)) H (b V) V≤hitCount E H (start (a*V)) (a*V):=by
    apply card_le_card_of_injOn (fun i=>a*i)
    · intro i hi
      obtain ⟨idx,h⟩:=mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp idx) ap),?_⟩
      rwa [eq,show a*b V+c+a*i=a*(b V+i)+c by ring]
    · intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left ap e
  have high:=div_le_div_of_nonneg_right (by exact_mod_cast bound :
    (hitCount (fun h n=>E h (a*n+c)) H (b V) V:ℝ)≤(hitCount E H (start (a*V)) (a*V):ℝ)) (Nat.cast_nonneg (α:=ℝ) V)
  apply high.trans_eq
  change _=(a:ℝ)*((hitCount E H (start (a*V)) (a*V):ℝ)/((a*V:ℕ):ℝ))
  push_cast;field_simp

/-- Every polynomial of odd degree, including degree one. -/
theorem all_odd_sizes (A:ℕ[X]) (odd:Odd A.natDegree) (H:ℕ) :
    zeroDensity (fun h n=>occurs h (A.eval n)) H := by
  obtain ⟨m,deg⟩:=odd
  rcases Nat.eq_zero_or_pos m with eq|mp
  · subst m
    have ad:A.natDegree=1:=by omega
    have aff (n:ℕ):A.eval n=A.coeff 1*n+A.coeff 0:=by
      rw [eval_eq_sum_range' (n:=2) (by omega) n,Finset.sum_range_succ,Finset.sum_range_succ]
      simp;omega
    have slope:0<A.coeff 1:=by
      rw [←ad,coeff_natDegree];exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr (by intro e;rw [e,natDegree_zero] at ad;omega))
    have all:zeroDensity occurs H:=by
      have loc:∀ p:ℕ,p.Prime → Odd p → zeroDensity (fun h n=>occursAt h p n) H:=by
        intro p prime oddp b
        exact subroot_prime_windows p prime oddp (fun _=>H) b
          ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (H:ℝ))
      have out:=(polynomial_divisor_criterion X (by simp) H).mpr ⟨2,fun p _ hp ho=>by simpa using loc p hp ho⟩
      simpa using out
    simpa only [aff] using affine_density all (A.coeff 1) (A.coeff 0) slope
  · exact odd_polynomial_density A m mp (by omega) H

theorem all_odd_budgets (A:ℕ[X]) (odd:Odd A.natDegree) (H:ℕ) :
    zeroDensity (fun h n=>budgetOccurs h (A.eval n)) H :=
  (polynomial_budget_iff A (by obtain ⟨m,hm⟩:=odd;omega) H).mpr (all_odd_sizes A odd H)

theorem all_odd_lattices (A:ℕ[X]) (odd:Odd A.natDegree) (t:ℕ) :
    zeroDensity (fun _ n=>latticeOccurs t (A.eval n)) t := by
  let B:ℕ[X]:=C 2*A+C 1
  have bd:B.natDegree=A.natDegree:=by dsimp [B];rw [natDegree_add_C,natDegree_C_mul (by decide : (2:ℕ)≠0)]
  have rare:=all_odd_budgets B (bd ▸ odd) (2*t)
  apply lee_of_polynomial_budget A t
  simpa [B] using rare

#print axioms affine_density
#print axioms all_odd_sizes
#print axioms all_odd_budgets
#print axioms all_odd_lattices
end Green33PolynomialCurvature
