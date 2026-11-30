import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Finite likelihoods for a test against uniform sampling -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def variation (L : Ω → ℝ) := (∑ x : Ω,|L x-1|)/(2*Fintype.card Ω)
noncomputable def squareError (L : Ω → ℝ) := (∑ x : Ω,(L x-1)^2)/(Fintype.card Ω:ℝ)
noncomputable def unsupported (L : Ω → ℝ) := ((univ.filter (fun x => L x=0)).card:ℝ)/(Fintype.card Ω:ℝ)

theorem quadratic_upper (L : Ω → ℝ) : 4*(variation L)^2≤ squareError L := by
  have p : (0:ℝ)< Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α:=Ω)
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun x : Ω => |L x-1|)
  simp only [card_univ,sq_abs] at h
  unfold variation squareError
  field_simp [p.ne']
  nlinarith only [h]

theorem support_lower (L : Ω → ℝ) (mean : ∑ x : Ω,L x=Fintype.card Ω) : unsupported L≤ variation L := by
  have p : (0:ℝ)< Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α:=Ω)
  have b (x : Ω) : L x-1+(if L x=0 then 2 else 0)≤|L x-1| := by
    by_cases zero : L x=0 <;> simp [zero,le_abs_self] <;> norm_num
  have sum := sum_le_sum (s:=univ) fun x _ => b x
  rw [sum_add_distrib,sum_sub_distrib,mean,←sum_filter] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self,zero_add] at sum
  unfold unsupported variation
  apply (div_le_div_iff₀ p (mul_pos (by norm_num) p)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right sum p.le]

theorem support_exact (L : Ω → ℝ) (mean : ∑ x : Ω,L x=Fintype.card Ω)
    (heavy : ∀ x,L x≠0 → 1≤ L x) : variation L=unsupported L := by
  have p : (0:ℝ)< Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α:=Ω)
  have eq (x : Ω) : |L x-1|=L x-1+(if L x=0 then 2 else 0) := by
    by_cases zero : L x=0
    · norm_num [zero]
    · simp [zero,abs_of_nonneg (sub_nonneg.mpr (heavy x zero))]
  unfold variation unsupported
  simp_rw [eq]
  rw [sum_add_distrib,sum_sub_distrib,mean,←sum_filter]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sub_self,zero_add]
  field_simp [p.ne']

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.quadratic_upper
#print axioms Green51HiddenFlatSampling.support_lower
#print axioms Green51HiddenFlatSampling.support_exact
