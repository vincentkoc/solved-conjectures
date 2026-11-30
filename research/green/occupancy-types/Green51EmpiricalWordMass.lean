import Green51CentralBinomialWeight
import Green51WordMultiplicityCounts

/-! # Multinomial mass at its empirical proportions -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical
variable {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def word_mass (m : J → ℕ) (b : ℕ) : ℝ :=
  (Nat.multinomial univ m:ℝ)*∏ j:J,((m j:ℝ)/b)^m j

noncomputable def scaled_hit (k : ℕ) := hit_rate k*exp k

theorem hit_times_power (k : ℕ) : hit_rate k*(k:ℝ)^k=(k.factorial:ℝ) := by
  rcases k with _|k
  · simp [hit_rate]
  · unfold hit_rate
    exact div_mul_cancel₀ _ (by positivity)

theorem word_mass_identity (m : J → ℕ) {b : ℕ} (bp : 0<b) (total : (∑ j,m j)=b) :
    word_mass m b*(∏ j,hit_rate (m j))=hit_rate b := by
  have fact : (Nat.multinomial univ m:ℝ)*(∏ j:J,((m j).factorial:ℝ))=(b.factorial:ℝ) := by
    exact_mod_cast (show Nat.multinomial univ m*(∏ j:J,(m j).factorial)=b.factorial by
      rw [mul_comm,Nat.multinomial_spec,total])
  unfold word_mass
  simp only [div_pow,prod_div_distrib,prod_pow_eq_pow_sum,total]
  apply mul_right_cancel₀ (pow_ne_zero b (by positivity : (b:ℝ)≠0))
  rw [hit_times_power]
  calc
    _ = (Nat.multinomial univ m:ℝ)*((∏ j,hit_rate (m j))*(∏ j,(m j:ℝ)^m j)) := by field_simp
    _ = _ := by rw [←prod_mul_distrib];simpa only [hit_times_power] using fact

theorem scaled_identity (m : J → ℕ) {b : ℕ} (bp : 0<b) (total : (∑ j,m j)=b) :
    word_mass m b*(∏ j,scaled_hit (m j))=scaled_hit b := by
  have re : (∑ j:J,(m j:ℝ))=b := by exact_mod_cast total
  simp only [scaled_hit,prod_mul_distrib,←exp_sum,re,←mul_assoc,word_mass_identity m bp total]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.word_mass
#print axioms Green51OccupancyTypes.scaled_hit
#print axioms Green51OccupancyTypes.hit_times_power
#print axioms Green51OccupancyTypes.word_mass_identity
#print axioms Green51OccupancyTypes.scaled_identity
