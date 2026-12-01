import Green51FrobeniusShearExponents
import Green51MixedWeightCharacterBound

/-! # Character means for a finite list of normalized Frobenius shear terms -/

open scoped Pointwise

open Finset Green51ReciprocalCubes Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def shearMean (t : ℕ) (c : ℕ → K) : ℝ :=
  ((∑ x : K,additive (tower t c x) : ℤ):ℝ)/(Fintype.card K:ℝ)

theorem mean_le_one (t : ℕ) (c : ℕ → K) : |shearMean t c| ≤ 1 := by
  classical
  have pos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have count : |∑ x : K,additive (tower t c x)| ≤ (Fintype.card K:ℤ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
    have unit (v : K) : |additive v| = 1 := by
      have binary : ∀ z : F, z = 0 ∨ z = 1 := by decide
      rcases binary (Algebra.trace F K v) with h|h <;> simp [additive,h,sign_zero,sign_one]
    simp [unit]
  rw [shearMean,abs_div,abs_of_pos pos,div_le_one pos]
  exact_mod_cast count

theorem mean_drop {t : ℕ} (c : ℕ → K) (zero : c t = 0) : shearMean (t+1) c = shearMean t c := by
  simp [shearMean,tower,sum_range_succ,zero]

theorem linear_nonnegative (c : ℕ → K) : 0 ≤ shearMean 1 c := by
  classical
  have one (x : K) : tower 1 c x = c 0*x := by
    rw [tower,Finset.sum_range_one]
    norm_num
  simp only [shearMean,one,orthogonal]
  split <;> positivity

theorem highest_bound {t : ℕ} (pos : 0 < t) (c : ℕ → K) (nonzero : c t ≠ 0) :
    |shearMean (t+1) c|^(2^(t+1)) ≤ (((weight (bits t)-1)*2^(t+1):ℕ):ℝ)/(Fintype.card K:ℝ) := by
  have two : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) pos.ne'
  have large : 1 < weight (bits t) := by rw [weight_bits]; omega
  have val := single_character_bound (bits t) (c t) (t+1) (bits_le t) large (by simp [bits])
    (bits_injective t) nonzero (tower t c) (short_tower t c)
  have form (x : K) : tower (t+1) c x = c t*x^(weight (bits t))+tower t c x := by
    simp [tower,sum_range_succ,weight_bits,add_comm]
  simpa only [shearMean,form] using val

end Green51ReducedTrace

#print axioms Green51ReducedTrace.mean_le_one
#print axioms Green51ReducedTrace.mean_drop
#print axioms Green51ReducedTrace.linear_nonnegative
#print axioms Green51ReducedTrace.highest_bound
