import Green51FiniteTypeEntropy
import Green51PermutationHitRate

/-! # Uniform square-root cost of conditioning on the sample size -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical

noncomputable def central_mass (k l : ℕ) := binomial_atom (k+l) k ((k:ℝ)/(k+l)) ((l:ℝ)/(k+l))

theorem hit_quotient {k l : ℕ} (kp : 0<k) (lp : 0<l) :
    central_mass k l*hit_rate k*hit_rate l=hit_rate (k+l) := by
  have kc : (0:ℝ)<k := by exact_mod_cast kp
  have lc : (0:ℝ)<l := by exact_mod_cast lp
  have eq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
  rw [Nat.add_sub_cancel_left] at eq
  have re : (((k+l).choose k:ℝ)*(k.factorial:ℝ)*l.factorial)=((k+l).factorial:ℝ) := by exact_mod_cast eq
  unfold central_mass binomial_atom hit_rate
  rw [Nat.add_sub_cancel_left,Nat.cast_add,div_pow,div_pow,pow_add]
  field_simp
  nlinarith only [re]

theorem stirling_upper {k : ℕ} (kp : 0<k) : Stirling.stirlingSeq k≤Stirling.stirlingSeq 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  exact Stirling.stirlingSeq'_antitone (Nat.zero_le l)

theorem central_identity {k l : ℕ} (kp : 0<k) (lp : 0<l) :
    central_mass k l * (Stirling.stirlingSeq k*sqrt (2*k)) * (Stirling.stirlingSeq l*sqrt (2*l))=
    Stirling.stirlingSeq (k+l)*sqrt (2*((k:ℝ)+l)) := by
  have h := hit_quotient kp lp
  rw [hit_stirling kp,hit_stirling lp,hit_stirling (by omega : 0<k+l),Nat.cast_add,neg_add,exp_add] at h
  apply mul_right_cancel₀ (ne_of_gt (mul_pos (exp_pos (-(k:ℝ))) (exp_pos (-(l:ℝ)))))
  linear_combination h

theorem central_lower {k l : ℕ} (kp : 0<k) (lp : 0<l) :
    sqrt π≤central_mass k l*(Stirling.stirlingSeq 1)^2*sqrt (2*k) := by
  have mpos : 0<central_mass k l := atom_positive (by positivity) (by positivity) (Nat.le_add_right k l)
  have sp := Stirling.sqrt_pi_le_stirlingSeq (show k+l≠0 by omega)
  have kl : sqrt (2*(l:ℝ))≤ sqrt (2*((k:ℝ)+l)) := sqrt_le_sqrt (by linarith only [show (0:ℝ)≤k by positivity])
  have sl : 0< sqrt (2*(l:ℝ)) := by positivity
  have sk := Stirling.sqrt_pi_le_stirlingSeq kp.ne'
  have st := Stirling.sqrt_pi_le_stirlingSeq lp.ne'
  apply le_of_mul_le_mul_right _ sl
  calc
    sqrt π*sqrt (2*l) ≤ Stirling.stirlingSeq (k+l)*sqrt (2*((k:ℝ)+l)) :=
      mul_le_mul sp kl (sqrt_nonneg _) ((sqrt_nonneg π).trans sp)
    _ = central_mass k l*(Stirling.stirlingSeq k*sqrt (2*k))*(Stirling.stirlingSeq l*sqrt (2*l)) := (central_identity kp lp).symm
    _ ≤ _ := by
      have prod := mul_le_mul (stirling_upper kp) (stirling_upper lp) ((sqrt_nonneg π).trans st) ((sqrt_nonneg π).trans (sk.trans (stirling_upper kp)))
      have scaled := mul_le_mul_of_nonneg_left prod (show 0≤central_mass k l*sqrt (2*k)*sqrt (2*l) by positivity)
      nlinarith only [scaled]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.central_mass
#print axioms Green51OccupancyTypes.hit_quotient
#print axioms Green51OccupancyTypes.stirling_upper
#print axioms Green51OccupancyTypes.central_identity
#print axioms Green51OccupancyTypes.central_lower
