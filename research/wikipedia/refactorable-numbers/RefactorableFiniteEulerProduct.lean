import RefactorablePrimeFactorWeight
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Algebra.Order.Field.GeomSum

/-! The reciprocal sum for the factor weight is bounded by a finite Euler product. -/
namespace RefactorableNumber.SquareRootCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

noncomputable def harmonicWeight (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => factorWeight z n / n,by simp⟩

theorem harmonic_mult (z : ℝ) : (harmonicWeight z).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [harmonicWeight,(weight_mult z).map_one],?_⟩
  intro m n _ _ cop
  change factorWeight z (m*n) / ((m*n : ℕ):ℝ) = _ * _
  rw [(weight_mult z).map_mul_of_coprime cop,Nat.cast_mul]
  exact div_mul_div_comm _ _ _ _ |>.symm

theorem prime_weight {z : ℝ} {p : ℕ} (hp : p.Prime) : factorWeight z p = z := by
  rw [weight_apply z hp.ne_zero]
  have eq : simpleFactors p = {p} := by
    ext a
    simp [simpleFactors,hp.primeFactors]
    rintro rfl
    simp [hp.factorization]
  simp [eq]

theorem local_euler_bound {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ j ∈ range (e+1), harmonicWeight z (p^j)) ≤ 1+z/p+2/(p:ℝ)^2 := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have two : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : harmonicWeight z 1=1 := (harmonic_mult z).map_one
  have first : harmonicWeight z p=z/p := by change factorWeight z p / _ = _; rw [prime_weight hp]
  cases e with
  | zero =>
    simp only [zero_add,Finset.sum_range_one,pow_zero,one]
    linarith [div_nonneg hz pp.le,show 0 ≤ 2/(p:ℝ)^2 by positivity]
  | succ k =>
    rw [show k+1+1=2+k by omega,sum_range_add]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,one,first]
    apply add_le_add_right
    let t : ℝ := (p:ℝ)⁻¹
    have pos : 0 < t := inv_pos.mpr pp
    have half : t ≤ 1/2 := by simpa only [t,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) two
    have each (i : ℕ) : harmonicWeight z (p^(2+i)) ≤ t^(2+i) := by
      have hb : factorWeight z (p^(2+i)) ≤ 1 := by
        rw [weight_apply z (pow_ne_zero _ hp.ne_zero)]
        exact pow_le_one₀ hz small
      change factorWeight z _ / ((p^(2+i):ℕ):ℝ) ≤ _
      calc
        _ ≤ 1 / ((p^(2+i):ℕ):ℝ) := div_le_div_of_nonneg_right hb (by positivity)
        _ = _ := by simp [t,one_div]
    have series : ∑ i ∈ range k,t^i ≤ (1-t)⁻¹ := by
      have lt : t < 1 := by linarith
      rw [← tsum_geometric_of_lt_one pos.le lt]
      exact (summable_geometric_of_lt_one pos.le lt).sum_le_tsum _ (fun _ _ => by positivity)
    calc
      _ ≤ ∑ i ∈ range k,t^(2+i) := sum_le_sum (fun i _ => each i)
      _ = t^2*∑ i ∈ range k,t^i := by simp [pow_add,mul_sum]
      _ ≤ t^2*(1-t)⁻¹ := mul_le_mul_of_nonneg_left series (sq_nonneg _)
      _ ≤ t^2*2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      _ = _ := by simp [t,div_eq_mul_inv,mul_comm]

theorem harmonic_euler_bound {z : ℝ} (hz : 0 ≤ z) (small : z ≤ 1) (N : ℕ) :
    (∑ n ∈ Ioc 0 N,factorWeight z n / n) ≤
      ∏ p ∈ N.factorial.primeFactors, (1+z/p+2/(p:ℝ)^2) := by
  let h := harmonicWeight z
  let g : ArithmeticFunction ℝ := h*(ζ : ArithmeticFunction ℕ)
  have hm : g.IsMultiplicative := (harmonic_mult z).mul isMultiplicative_zeta.natCast
  have sub : Ioc 0 N ⊆ N.factorial.divisors := by
    intro n hn
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2,Nat.factorial_ne_zero N⟩
  calc
    _ ≤ ∑ n ∈ N.factorial.divisors,h n := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro n _ _
      exact div_nonneg (weight_nonneg hz n) (Nat.cast_nonneg n)
    _ = g N.factorial := coe_mul_zeta_apply.symm
    _ = ∏ p ∈ N.factorial.primeFactors, ∑ j ∈ range (N.factorial.factorization p+1), h (p^j) := by
      rw [hm.multiplicative_factorization _ (Nat.factorial_ne_zero _)]
      apply prod_congr N.factorial.support_factorization
      intro p hp
      change (h*(ζ : ArithmeticFunction ℕ)) _ = _
      rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    _ ≤ _ := by
      apply prod_le_prod
      · intro p _
        exact sum_nonneg (fun j _ => div_nonneg (weight_nonneg hz _) (Nat.cast_nonneg _))
      · intro p hp
        exact local_euler_bound hz small (Nat.prime_of_mem_primeFactors hp) _

#print axioms RefactorableNumber.SquareRootCount.local_euler_bound
#print axioms RefactorableNumber.SquareRootCount.harmonic_euler_bound

end RefactorableNumber.SquareRootCount
