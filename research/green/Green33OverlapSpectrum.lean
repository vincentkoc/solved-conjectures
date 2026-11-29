import Green33SlideOverlapEnergy

/-! The Fourier transform of an overlap counts ordered differences. -/
namespace Green33DifferenceMixing
open Finset Green33SlideConcentration
open scoped Classical ComplexConjugate
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def indicator (S:Finset G) (x:G):ℂ:=if x∈S then 1 else 0

private theorem transform_indicator (S:Finset G) (χ:AddChar G ℂ):
    transform (indicator S) χ=∑ s∈S,χ s:=by
  simp [transform,indicator,ite_mul]

private theorem correlate_indicator (S:Finset G) (t:G):
    correlation (indicator S) t=(overlap S t:ℂ):=by
  have self (x:G):conj (indicator S x)=indicator S x:=by by_cases hit:x∈S <;> simp [indicator,hit]
  simp only [correlation,self]
  simp only [indicator,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp [overlap]

/-- The total squared nontrivial Fourier mass of a finite subset. -/
theorem mask_mass (S:Finset G):
    ∑ χ∈(univ:Finset (AddChar G ℂ)).erase 0,‖∑ s∈S,χ s‖^2 =
      (S.card:ℝ)*(Fintype.card G-S.card:ℝ) := by
  have h:=parseval (indicator S)
  simp_rw [transform_indicator] at h
  have norm (x:G):‖indicator S x‖^2=if x∈S then (1:ℝ) else 0:=by by_cases hit:x∈S <;> simp [indicator,hit]
  simp only [norm] at h
  have mass: (∑ x:G,if x∈S then (1:ℝ) else 0)=S.card:=by simp
  rw [mass,←sum_erase_add _ _ (mem_univ (0:AddChar G ℂ))] at h
  simp only [AddChar.zero_apply,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast] at h
  linarith only [h]

/-- Invert the overlap of S at one translation. -/
theorem overlap_spectrum (S:Finset G) (t:G) :
    (Fintype.card G:ℂ)*overlap S t =
      ∑ χ:AddChar G ℂ,χ (-t)*((‖∑ s∈S,χ s‖^2:ℝ):ℂ) := by
  have h:=invert (correlation (indicator S)) t
  rw [correlate_indicator] at h
  simp only [transform_correlation,transform_indicator] at h
  rw [←h]
  apply sum_congr rfl
  intro χ _
  rw [mul_comm (conj _),Complex.mul_conj',Complex.ofReal_pow]

#print axioms mask_mass
#print axioms overlap_spectrum
end Green33DifferenceMixing
