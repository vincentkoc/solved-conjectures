import Green51DecoderCoefficientEnergy
import Green51ReciprocalPowerCorrelation

/-! # Finite budgets for a growing number of polynomial observations -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green53PolynomialColours Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51ReciprocalPowers

variable {X V : Type*} [Fintype X] [Nonempty X] [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem best_character (f : X → V) (w : X → ℤ) (g : V → F)
    (size : Fintype.card V=Fintype.card (Module.Dual F V)) :
    ∃ l : Module.Dual F V,
    (((∑ x : X,w x*sign (g (f x)):ℤ):ℝ)/(Fintype.card X:ℝ))^2 ≤
      (Fintype.card V:ℝ)*((characterTotal f w l:ℝ)/(Fintype.card X:ℝ))^2 := by
  classical
  obtain ⟨l,_,large⟩ := exists_max_image (univ : Finset (Module.Dual F V)) (fun l => (characterTotal f w l)^2) univ_nonempty
  refine ⟨l,?_⟩
  have budget := (decoder_square f w g size).trans (sum_le_sum large)
  simp only [sum_const,card_univ,nsmul_eq_mul,←size] at budget
  have convert : (((∑ x : X,w x*sign (g (f x)):ℤ):ℝ))^2 ≤ (Fintype.card V:ℝ)*(characterTotal f w l:ℝ)^2 := by exact_mod_cast budget
  rw [div_pow,div_pow,←mul_div_assoc]
  exact div_le_div_of_nonneg_right convert (by positivity)

theorem spectral_decoder_budget {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {j : ℕ}
    (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0) (P : K → V)
    (degrees : ∀ l : Module.Dual F V,Degree s (fun x => l (P x))) (g : V → F)
    (size : Fintype.card V=Fintype.card (Module.Dual F V)) :
    |((∑ x : K,additive (c*x⁻¹^j)*sign (g (P x)):ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (Fintype.card V:ℝ)^(2^s)*(spectralCost j s (Fintype.card K):ℝ)/((Fintype.card K:ℝ)-1) := by
  obtain ⟨l,h⟩ := best_character P (fun x => additive (c*x⁻¹^j)) g size
  have scaled := pow_le_pow_left₀ (sq_nonneg _) h (2^s)
  have bridge (x : ℝ) : |x|^(2^(s+1)) = (x^2)^(2^s) := by
    rw [show (2:ℕ)^(s+1) = 2*2^s by rw [pow_succ,Nat.mul_comm],pow_mul,sq_abs]
  have comparison := spectral_polynomial_budget pos s nonzero _ (degrees l)
  rw [bridge] at comparison ⊢
  rw [mul_pow] at scaled
  exact scaled.trans (by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left comparison (by positivity))

theorem decoder_budget {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {j : ℕ}
    (pos : 0<j) (s : ℕ) {c : K} (nonzero : c≠0) (P : K → V)
    (degrees : ∀ l : Module.Dual F V,Degree s (fun x => l (P x))) (g : V → F)
    (size : Fintype.card V=Fintype.card (Module.Dual F V)) :
    |((∑ x : K,additive (c*x⁻¹^j)*sign (g (P x)):ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤
      (Fintype.card V:ℝ)^(2^s)*(cost j s:ℝ)/((Fintype.card K:ℝ)-1) := by
  apply (spectral_decoder_budget pos s nonzero P degrees g size).trans
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := K)))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast spectral_le pos s (Fintype.card K)) (by positivity)

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.best_character
#print axioms Green51ReciprocalPowers.spectral_decoder_budget
#print axioms Green51ReciprocalPowers.decoder_budget
