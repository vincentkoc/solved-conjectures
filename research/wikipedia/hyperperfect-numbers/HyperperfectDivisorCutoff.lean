import HyperperfectFinitePopulation
import CunninghamJonesUniformDivisors

/-! # A uniform bound for the large-prime contribution -/

open Finset Nat Real
namespace HyperperfectNumber.Population

theorem divisor_cutoff {X K m : ℕ} (hk : 0 < K) (hm : 1 < m) (mx : m ≤ X)
    (cut : 2^(2^(30*K)) ≤ X) :
    (((cofactorBound m).divisors.card):ℝ) ≤ exp (Real.log X/(2*(K:ℝ))) := by
  have size := cofactor_size hm
  have h := CunninghamChain.JonesOrderSparsity.divisors_pow_le (N:=X) (B:=4) (K:=2*K)
    (n:=cofactorBound m) (by omega) size.1 (size.2.trans (Nat.pow_le_pow_left mx _))
    (by simpa only [show 3*(2*K*(4+1))=30*K by ring] using cut)
  let D := (cofactorBound m).divisors.card
  have pos : 0 < D := card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,size.1.ne'⟩⟩
  have dpos : 0 < (D:ℝ) := by exact_mod_cast pos
  have kpos : 0 < 2*(K:ℝ) := by exact_mod_cast (show 0 < 2*K by omega)
  have logs := log_le_log (pow_pos dpos (2*K))
    (show (D:ℝ)^(2*K) ≤ (X:ℝ) by exact_mod_cast h)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at logs
  change (D:ℝ) ≤ _
  rw [←log_le_iff_le_exp dpos,le_div_iff₀ kpos]
  linarith only [logs]

theorem uniform_population_bound {X Y K : ℕ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hk : 0 < K) (cut : 2^(2^(30*K)) ≤ X) :
    ((population X).card:ℝ) ≤ (smoothNumbersUpTo X (Y+1)).card +
      (X:ℝ)/(Y:ℝ) + (X:ℝ)/(Y:ℝ)*exp (Real.log X/(2*(K:ℝ))) := by
  let v := exp (Real.log X/(2*(K:ℝ)))
  have bound : ∀ m ∈ Ioc 1 (X/Y), (cofactorBound m).divisors.card ≤ ⌊v⌋₊ := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hm
    exact Nat.le_floor (divisor_cutoff hk lo (hi.trans (Nat.div_le_self ..)) cut)
  apply (finite_population_bound hy hxy bound).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by positivity)) _

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.divisor_cutoff
#print axioms HyperperfectNumber.Population.uniform_population_bound
