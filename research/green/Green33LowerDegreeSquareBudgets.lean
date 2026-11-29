import Green33PolynomialSquareDensity

/-! A concrete subdegree family of perturbed square budgets. -/
namespace Green33PolynomialBudgets
open Polynomial Finset Filter
open scoped Classical Topology

/-- For natural-coefficient polynomials of strictly smaller degree,
the quotient tends to zero along all natural inputs. -/
theorem lower_degree_ratio (R P:ℕ[X]) (less:R.natDegree<P.natDegree) :
    Tendsto (fun n:ℕ=>((R.eval n:ℕ):ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0) := by
  have cap (n:ℕ) (np:0<n): n*R.eval n≤R.eval 1*P.eval n:=by
    have bound:R.eval n≤R.eval 1*n^R.natDegree:=by
      rw [eval_eq_sum_range,eval_eq_sum_range (1:ℕ),sum_mul]
      apply sum_le_sum
      intro i hi
      simp only [one_pow,mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right np (Nat.le_of_lt_succ (mem_range.mp hi)))
    have large:n^(R.natDegree+1)≤P.eval n:=(Nat.pow_le_pow_right np less).trans
      (power_le_eval P (by intro h;simp [h] at less) _)
    calc
      _ ≤ n*(R.eval 1*n^R.natDegree):=Nat.mul_le_mul_left _ bound
      _ = R.eval 1*n^(R.natDegree+1):=by ring
      _ ≤ _:=Nat.mul_le_mul_left _ large
  have lim:Tendsto (fun n:ℕ=>((R.eval 1:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0):=tendsto_natCast_atTop_atTop.const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _ lim
  filter_upwards [eventually_ge_atTop 1] with n np
  have non:P≠0:=by intro h;simp [h] at less
  have vp:0<((P.eval n:ℕ):ℝ):=by exact_mod_cast (lt_of_lt_of_le (pow_pos np _) (power_le_eval P non n))
  apply (div_le_div_iff₀ vp (by exact_mod_cast np : 0<(n:ℝ))).mpr
  have real:(n:ℝ)*((R.eval n:ℕ):ℝ)≤((R.eval 1:ℕ):ℝ)*((P.eval n:ℕ):ℝ):=by exact_mod_cast cap n np
  linarith only [real]

/-- In particular every fixed lower-degree additive perturbation of
a positive multiple of a polynomial square has zero witness density. -/
theorem lower_degree_square_density (P R:ℕ[X]) (less:R.natDegree<P.natDegree) (a H:ℕ) (ap:0<a) :
    zeroDensity (fun h n=>Green33AbelianDefect.occurs h (a*(P.eval n)^2+R.eval n)) H := by
  let A:ℕ[X]:=C a*P^2+R
  have pd:0<P.natDegree:=by omega
  have hd:(C a*P^2).natDegree=2*P.natDegree:=by rw [natDegree_C_mul ap.ne',natDegree_pow]
  have ad:0<A.natDegree:=by
    dsimp [A];rw [natDegree_add_eq_left_of_natDegree_lt (by omega : R.natDegree<(C a*P^2).natDegree),hd];omega
  have ev (n:ℕ):A.eval n=a*(P.eval n)^2+R.eval n:=by simp [A]
  have rare:=perturbed_polynomial_density A P ad pd a H ap R.eval (by simp [ev])
    (by intro n;rw [ev];omega) (lower_degree_ratio R P less)
  simpa only [ev] using rare

#print axioms lower_degree_ratio
#print axioms lower_degree_square_density
end Green33PolynomialBudgets
