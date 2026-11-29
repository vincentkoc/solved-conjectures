import ThetaAmplitudeGaussModel
import ThetaGaussAmplitudePhase
import ThetaFiniteProjection

/-! The Gauss-phase polynomial approximant at prime level is an odd, uniformly bounded real test after rescaling. -/
namespace Arxiv.«2501.03234».ThetaPrimeFourierWitness
open Finset Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaConductorPolynomials
open ThetaAmplitudeGaussModel ThetaPrimeGaussTest ThetaPolynomialGaussTest ThetaOddCharacterMean
open ThetaShortPrimeOrthogonality ThetaGaussAmplitudePhase ThetaDirichletRows ThetaFiniteProjection
open scoped ZMod ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def coefficient (P : Poly) (χ : DirichletCharacter ℂ p) := if χ∈good p then multiplier χ*eval χ P else 0

private theorem inverted (χ : DirichletCharacter ℂ p) (i : Index) :
    monomial χ⁻¹ i=monomial χ i.swap := by
  change χ⁻¹ _*conj (χ⁻¹ _)=χ _*conj (χ _)
  rw [←MulChar.star_apply',←MulChar.star_apply']
  simp [mul_comm]

theorem inverse_bound (P : Poly) (x : (ZMod p)ˣ) : ‖gaussTest (fun χ => eval χ⁻¹ P) x‖ ≤ size P := by
  classical
  rw [gaussTest,norm_div,norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos p)))]
  have E : (∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*eval χ⁻¹ P)=
      ∑ i∈P.coeff.support,P.coeff i*(∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*monomial χ i.swap) := by
    simp only [expansion,mul_sum,inverted];rw [sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro χ _;ring
  rw [E,size,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum (fun i _ => by rw [norm_mul];exact mul_le_mul_of_nonneg_left (monomial_bound i.swap x) (norm_nonneg _)))

private theorem inv_odd {χ : DirichletCharacter ℂ p} (h : χ∈oddChars p) : χ⁻¹∈oddChars p := by
  rw [mem_odd] at *
  change χ⁻¹ _ = -1
  rw [MulChar.inv_apply_eq_inv',show χ (-1) = -1 from h];simp

theorem formula (P : Poly) (u : (ZMod p)ˣ) (h₂ : IsUnit (2:ZMod p)) :
    (p:ℂ)*model (coefficient (p:=p) P) (u:ZMod p).val =
    (I/(Real.pi:ℂ))*gaussTest (fun χ => eval χ⁻¹ P) (h₂.unit*u)⁻¹ := by
  classical
  have eq (χ : DirichletCharacter ℂ p) :
      phase (h₂.unit*u)⁻¹ χ=χ 2*χ (u:ZMod p) := by
    simp only [phase,ZMod.inv_coe_unit,inv_inv,Units.val_mul,IsUnit.unit_spec,map_mul]
  have t : (p:ℂ)≠0 := by exact_mod_cast (NeZero.ne p)
  have pt : (p.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos p)).ne'
  simp only [model,coefficient,ite_mul,zero_mul,←sum_filter,chars_eq,symbol,ZMod.natCast_zmod_val,
    gaussTest,eq,mul_sum]
  rw [show (univ.filter fun χ => χ∈oddChars p)=oddChars p from by ext χ;simp,←mul_div_assoc,mul_sum,sum_div]
  apply Finset.sum_bij' (fun χ _ => χ⁻¹) (fun χ _ => χ⁻¹)
    (fun χ h => inv_odd h) (fun χ h => inv_odd h) (fun χ _ => inv_inv χ) (fun χ _ => inv_inv χ)
  intro χ _
  simp only [inv_inv,multiplier,←MulChar.star_apply']
  field_simp [Real.pi_ne_zero];simp only [starRingEnd_apply] <;> ring

theorem bounded (P : Poly) (u : (ZMod p)ˣ) (h₂ : IsUnit (2:ZMod p)) :
    ‖(p:ℂ)*model (coefficient (p:=p) P) (u:ZMod p).val‖ ≤ size P/Real.pi := by
  rw [formula P u h₂,norm_mul,norm_div,norm_I,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_left (inverse_bound P (h₂.unit*u)⁻¹) (inv_nonneg.mpr Real.pi_pos.le)

theorem negative (P : Poly) (u : (ZMod p)ˣ) :
    model (coefficient (p:=p) P) ((-u:(ZMod p)ˣ):ZMod p).val= -model (coefficient (p:=p) P) (u:ZMod p).val := by
  classical
  simp only [model,coefficient,ite_mul,zero_mul,←sum_filter,chars_eq,symbol,ZMod.natCast_zmod_val,Units.val_neg,←sum_neg_distrib]
  apply sum_congr rfl;intro χ hχ
  rw [((mem_odd _).mp (Finset.mem_filter.mp hχ).2).eval_neg,map_neg,mul_neg]

#print axioms inverse_bound
#print axioms formula
#print axioms bounded
#print axioms negative
end
end Arxiv.«2501.03234».ThetaPrimeFourierWitness
