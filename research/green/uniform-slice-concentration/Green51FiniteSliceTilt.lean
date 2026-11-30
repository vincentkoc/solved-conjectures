import Green51SubsetExchangeAverages
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A centered exponential bound for a finite interval of responses -/

open scoped Pointwise

open Finset Real
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators

theorem deviation_from_mean {ι : Type*} (S : Finset ι) (f : ι→ℝ) (x : ι) (hx : x∈S) {L : ℝ}
    (diff : ∀ y∈S, |f x-f y|≤L) : |f x-(∑ y∈S,f y)/S.card|≤L := by
  have pos : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have eq : f x-(∑ y∈S,f y)/S.card=(∑ y∈S,(f x-f y))/S.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ (ne_of_gt pos)]
  rw [eq,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  calc _ ≤ ∑ y∈S,|f x-f y| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _y∈S,L := sum_le_sum diff
       _ = _ := by simp [mul_comm]

theorem exponential_block {ι : Type*} (S : Finset ι) (live : S.Nonempty) (f : ι→ℝ) {L t : ℝ}
    (small : |t| *L≤1) (diff : ∀ x∈S,∀ y∈S,|f x-f y|≤L) :
    (∑ x∈S,exp (t*f x))/S.card≤exp ((t*L)^2)*exp (t*((∑ x∈S,f x)/S.card)) := by
  let m := (∑ x∈S,f x)/S.card
  let z (x : ι) := t*(f x-m)
  have d : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr live
  have zero : (∑ x∈S,z x)=0 := by
    simp only [z,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,m]
    field_simp [ne_of_gt d]
    ring
  have pt (x : ι) (hx : x∈S) : exp (z x)≤1+z x+(t*L)^2 := by
    have diam := deviation_from_mean S f x hx (diff x hx)
    have bound : |z x|≤|t| *L := by rw [abs_mul];exact mul_le_mul_of_nonneg_left diam (abs_nonneg _)
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (bound.trans small))
    have square : (z x)^2≤(t*L)^2 := by
      calc _ = |z x|^2 := (sq_abs _).symm
           _ ≤ (|t| * L)^2 := by simpa only [sq] using mul_self_le_mul_self (abs_nonneg _) bound
           _ = _ := by simp only [mul_pow,sq_abs]
    linarith only [h,square]
  have total := sum_le_sum pt
  simp only [sum_add_distrib,zero,add_zero,sum_const,nsmul_eq_mul,mul_one] at total
  have avg : (∑ x∈S,exp (z x))/S.card≤exp ((t*L)^2) := by
    apply le_trans _ (Real.add_one_le_exp ((t*L)^2))
    apply (div_le_iff₀ d).mpr
    nlinarith only [total]
  have fac (x : ι) : exp (t*f x)=exp (z x)*exp (t*m) := by rw [←exp_add];congr 1;dsimp [z];ring
  simp_rw [fac]
  rw [←sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right avg (exp_pos _).le

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.deviation_from_mean
#print axioms Green51UniformSliceConcentration.exponential_block
