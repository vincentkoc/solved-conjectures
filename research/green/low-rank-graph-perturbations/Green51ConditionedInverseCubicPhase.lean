import Green51InverseCubicCorrelation
import Green51PolynomialFibreCancellation

/-! # Uniform reciprocal cancellation on every observation fibre -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
variable {X : Type*} [Fintype X]

theorem fibre_maximum (L : X → V) (w : X → ℤ) (v : V) :
    ∃ l : Module.Dual F V, |(cellSum L w v:ℝ)/(Fintype.card X:ℝ)| ≤
       |((∑ x : X,w x*sign (l (L x)):ℤ):ℝ)/(Fintype.card X:ℝ)| := by
  classical
  let val (l : Module.Dual F V) := ((∑ x : X,w x*sign (l (L x)):ℤ):ℝ)/(Fintype.card X:ℝ)
  obtain ⟨l,_,maximal⟩ := exists_max_image (univ : Finset (Module.Dual F V)) (fun z => |val z|) univ_nonempty
  refine ⟨l,?_⟩
  rw [scaled_projection,abs_div,abs_of_nonneg (show 0 ≤ (Fintype.card (Module.Dual F V):ℝ) by positivity),div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,sign_abs,one_mul]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Module.Dual F V):ℝ)] using sum_le_sum maximal

theorem mixed_fibre_bound {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (L : K → V) (P : K → F) (d : ℕ)
    (degree : ∀ l : Module.Dual F V,Degree d (fun x => P x+l (L x)))
    (v : V) {a b : K} (active : a≠0 ∨ b≠0) :
    |(cellSum L (fun x : K => additive (phase a b x)*sign (P x)) v:ℝ)/(Fintype.card K:ℝ)|^(2^(d+1)) ≤
      (2*Real.sqrt (Fintype.card K:ℝ)+(zeroCost d:ℝ))/((Fintype.card K:ℝ)-1) := by
  classical
  obtain ⟨l,maximal⟩ := fibre_maximum L (fun x => additive (phase a b x)*sign (P x)) v
  have cap := mixed_polynomial_bound active d _ (degree l)
  simp only [sign_sum,←mul_assoc] at cap
  exact (pow_le_pow_left₀ (abs_nonneg _) maximal _).trans cap

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.fibre_maximum
#print axioms Green51CompressedCubicRows.mixed_fibre_bound
