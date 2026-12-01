import Green51VaryingInversePowerDecoders
import Green51ReciprocalExponentBoundary

/-! # Square-root and coprime exponent ranges for fixed observation rank -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green53PolynomialColours Green51ReciprocalCubes
open scoped Classical BigOperators Topology

namespace Green51ReciprocalPowers

variable (d r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] (j : ℕ → ℕ) (pos : ∀ n,0 < j n)

include pos

theorem fixed_observations
    (small : Tendsto (fun n => (((j n).gcd (Fintype.card (K n)-1):ℕ):ℝ)*
      ((j n:ℝ)+1)/((Fintype.card (K n):ℝ)-1)) atTop (𝓝 0))
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin r → F)
    (degrees : ∀ n (l : Module.Dual F (Fin r → F)), Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin r → F) → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹^(j n)))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  apply varying_distance d K j (fun _ => r) pos _ c nonzero P degrees g
  have scaled := small.const_mul (((2:ℝ)^r)^(2^d))
  simp only [mul_zero] at scaled
  convert scaled using 1
  funext n
  ring

theorem square_root_range
    (small : Tendsto (fun n => ((j n:ℝ)+1)^2/((Fintype.card (K n):ℝ)-1)) atTop (𝓝 0))
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin r → F)
    (degrees : ∀ n (l : Module.Dual F (Fin r → F)), Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin r → F) → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹^(j n)))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  apply fixed_observations d r K j pos _ c nonzero P degrees g
  apply squeeze_zero _ _ small
  · intro n
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := K n))
  · intro n
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := K n)))
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have le : (((j n).gcd (Fintype.card (K n)-1):ℕ):ℝ) ≤ (j n:ℝ) := by
      exact_mod_cast Nat.gcd_le_left (Fintype.card (K n)-1) (pos n)
    linarith

theorem coprime_range
    (coprime : ∀ n,(j n).Coprime (Fintype.card (K n)-1))
    (small : Tendsto (fun n => ((j n:ℝ)+1)/((Fintype.card (K n):ℝ)-1)) atTop (𝓝 0))
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → Fin r → F)
    (degrees : ∀ n (l : Module.Dual F (Fin r → F)), Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin r → F) → F) :
    Tendsto (fun n => (errors (fun x : K n => Algebra.trace F (K n) (c n*x⁻¹^(j n)))
      (fun x => g n (P n x)):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  apply fixed_observations d r K j pos _ c nonzero P degrees g
  simpa only [fun n => (coprime n).gcd_eq_one,Nat.cast_one,one_mul] using small

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.fixed_observations
#print axioms Green51ReciprocalPowers.square_root_range
#print axioms Green51ReciprocalPowers.coprime_range
