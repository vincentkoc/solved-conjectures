import Green51OcticModelSpectrum
import Green51PolynomialObservationCells

/-! # The uniform mass at zero in the octic observation model -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51TwistedGraphs

variable {X V : Type*} [Fintype X] [Nonempty X] [AddCommGroup V] [Module F V]
variable [Fintype V] [Fintype (Module.Dual F V)]

theorem mass_zero_lower (f : X → V) {ε : ℝ} (pos : 0 ≤ ε)
    (bound : ∀ l : Module.Dual F V,-ε ≤ ((∑ x : X,sign (l (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)) :
    (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-ε ≤ mass f 0 := by
  classical
  let m (l : Module.Dual F V) := ((∑ x : X,sign (l (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)
  have trivial : m 0=1 := by simp [m,sign_zero,Fintype.card_ne_zero]
  have total : 1 ≤ ∑ l : Module.Dual F V,(m l+ε) := calc
    (1:ℝ) = ∑ l : Module.Dual F V,if l=0 then 1 else 0 := by simp
    _ ≤ _ := sum_le_sum (fun l _ => by
      by_cases z : l=0
      · simp [z,trivial,pos]
      · rw [if_neg z];change 0 ≤ ((∑ x : X,sign (l (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)+ε;linarith [bound l])
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  rw [cell_projection]
  simp only [map_zero,sign_zero,Int.cast_one,one_mul]
  change 1/(Fintype.card (Module.Dual F V):ℝ)-ε≤(∑ l : Module.Dual F V,m l)/(Fintype.card (Module.Dual F V):ℝ)
  have size : 0 < (Fintype.card (Module.Dual F V):ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp [size.ne']
  linarith

theorem model_lower {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (D E A B : K →ₗ[F] V) :
    (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-4/Real.sqrt (Fintype.card K:ℝ) ≤
      mass (fun p : (K×K)×K => D (p.1.1^5)+E p.1.1+A p.1.2+B p.2) 0 := by
  classical
  apply mass_zero_lower _ (by positivity)
  intro l
  rw [triple_character]
  simp only [Fintype.card_prod,Nat.cast_mul,Int.cast_mul]
  by_cases ha : coefficient A l=0 <;> by_cases hb : coefficient B l=0
  all_goals simp only [ha,hb,ite_true,ite_false,Int.cast_natCast,Int.cast_zero,mul_zero,zero_mul,zero_div]
  all_goals try exact neg_nonpos.mpr (by positivity)
  have q : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have root : 0 < Real.sqrt (Fintype.card K:ℝ) := Real.sqrt_pos.2 q
  have sqroot := Real.sq_sqrt q.le
  have scaled : ((fifthSum (coefficient D l) (coefficient E l):ℝ)*(Fintype.card K:ℝ)*(Fintype.card K:ℝ))/
      ((Fintype.card K:ℝ)*(Fintype.card K:ℝ)*(Fintype.card K:ℝ))=
      (fifthSum (coefficient D l) (coefficient E l):ℝ)/(Fintype.card K:ℝ) := by field_simp [q.ne']
  rw [scaled]
  calc -(4/Real.sqrt (Fintype.card K:ℝ)) = (-4*Real.sqrt (Fintype.card K:ℝ))/(Fintype.card K:ℝ) := by
         field_simp [q.ne',root.ne']
         nlinarith only [sqroot]
       _ ≤ _ := div_le_div_of_nonneg_right (fifth_lower _ _) q.le

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.mass_zero_lower
#print axioms Green51TwistedGraphs.model_lower
