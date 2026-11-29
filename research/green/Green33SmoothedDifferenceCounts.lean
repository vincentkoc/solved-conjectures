import Green33OverlapSpectrum

/-! Spectral mixing for a pair of sampled maps. The fibres of either
map may have arbitrary multiplicity. -/
namespace Green33DifferenceMixing
open Finset Green33SlideConcentration
open scoped Classical ComplexConjugate
variable {G I J:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype J]

/-- Number of ordered solutions f(x)-g(y)+u-v=z with u,v in S. -/
def smoothedCount (f:I→G) (g:J→G) (S:Finset G) (z:G):ℕ:=
  ∑ x:I,∑ y:J,overlap S (z-f x+g y)

private noncomputable def term (f:I→G) (g:J→G) (S:Finset G) (z:G) (χ:AddChar G ℂ):ℂ:=
  χ (-z)*(∑ x:I,χ (f x))*conj (∑ y:J,χ (g y))*((‖∑ s∈S,χ s‖^2:ℝ):ℂ)

private theorem transform_count (f:I→G) (g:J→G) (S:Finset G) (z:G):
    (Fintype.card G:ℂ)*smoothedCount f g S z=∑ χ:AddChar G ℂ,term f g S z χ := by
  let V (χ:AddChar G ℂ) (x:I) (y:J):ℂ:=χ (-(z-f x+g y))*((‖∑ s∈S,χ s‖^2:ℝ):ℂ)
  have atom (χ:AddChar G ℂ) (x:I) (y:J):χ (-(z-f x+g y))=χ (-z)*χ (f x)*conj (χ (g y)):=by
    rw [show -(z-f x+g y)= -z+f x+ -(g y) from by abel,χ.map_add_eq_mul,χ.map_add_eq_mul,
      χ.map_neg_eq_inv (g y),AddChar.inv_apply_eq_conj]
  have dual (χ:AddChar G ℂ):(∑ x:I,∑ y:J,V χ x y)=term f g S z χ:=by
    simp only [V,atom,←sum_mul,←mul_sum,map_sum,term]
  have inner (x:I):(∑ y:J,∑ χ:AddChar G ℂ,V χ x y)=∑ χ:AddChar G ℂ,∑ y:J,V χ x y:=sum_comm
  calc
    _=∑ x:I,∑ y:J,(Fintype.card G:ℂ)*overlap S (z-f x+g y):=by simp [smoothedCount,mul_sum]
    _=∑ x:I,∑ y:J,∑ χ:AddChar G ℂ,V χ x y:=by simp only [V,overlap_spectrum]
    _=∑ χ:AddChar G ℂ,∑ x:I,∑ y:J,V χ x y:=by simp_rw [inner];exact sum_comm
    _=_:=by simp only [dual]

/-- A uniform count for every translate of a difference of two arbitrary
samples, smoothed by the differences of a single test set. -/
theorem smoothed_interval (f:I→G) (g:J→G) (S:Finset G) (z:G) (b c:ℝ) (hb:0≤b)
    (fb:∀ χ:AddChar G ℂ,χ≠0 → ‖∑ x:I,χ (f x)‖≤b)
    (gc:∀ χ:AddChar G ℂ,χ≠0 → ‖∑ y:J,χ (g y)‖≤c) :
    |(Fintype.card G:ℝ)*smoothedCount f g S z-(Fintype.card I:ℝ)*Fintype.card J*S.card^2|≤
      b*c*S.card*(Fintype.card G-S.card:ℝ) := by
  let F:=(univ:Finset (AddChar G ℂ)).erase 0
  have main:term f g S z 0=(Fintype.card I:ℂ)*Fintype.card J*(S.card:ℂ)^2:=by simp [term]
  have exact_count:=transform_count f g S z
  rw [←sum_erase_add _ _ (mem_univ (0:AddChar G ℂ)),main] at exact_count
  have error: (((Fintype.card G:ℝ)*smoothedCount f g S z-(Fintype.card I:ℝ)*Fintype.card J*S.card^2:ℝ):ℂ)=
      ∑ χ∈F,term f g S z χ:=by push_cast;linear_combination exact_count
  rw [←Real.norm_eq_abs,←Complex.norm_real,error]
  calc
    _≤∑ χ∈F,‖term f g S z χ‖:=norm_sum_le ..
    _≤∑ χ∈F,(b*c)*‖∑ s∈S,χ s‖^2:=by
      apply sum_le_sum
      intro χ mem
      have ne:χ≠0:=(mem_erase.mp mem).1
      simp only [term,norm_mul,χ.norm_apply,one_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖∑ s∈S,χ s‖)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (fb χ ne) (gc χ ne) (norm_nonneg _) hb) (sq_nonneg _)
    _=_:=by rw [←mul_sum,show (∑ χ∈F,‖∑ s∈S,χ s‖^2)=(S.card:ℝ)*(Fintype.card G-S.card:ℝ) from mask_mass S];ring

#print axioms smoothed_interval
end Green33DifferenceMixing
