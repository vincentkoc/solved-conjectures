import Green51ExactColourCellCount
import Green35SidonSamplingLaw

/-! # The marginal sampling law of every colour in a uniform assignment -/

open scoped Pointwise

open Finset Green35SidonRounding
open scoped Classical
namespace Green51ColouredSubbases

variable {G : Type*} [DecidableEq G] {L : ℕ}

theorem cell_weight (A B : Finset G) (sub : B⊆A) (i : Fin L) :
    (((univ.filter (fun f : A → Fin L => cell A f i=B)).card:ℕ):ℝ) =
      (L:ℝ)^A.card*weight A (fun _ => (L:ℝ)⁻¹) B := by
  rw [cell_word_count A B sub i,weight,prod_const,prod_const]
  have pos : 0<L := Nat.zero_lt_of_lt i.isLt
  have realpos : 0<(L:ℝ) := by exact_mod_cast pos
  have diff : 1-(L:ℝ)⁻¹=((L-1:ℕ):ℝ)/(L:ℝ) := by
    rw [Nat.cast_sub pos,Nat.cast_one]
    field_simp
  have size : B.card+(A\B).card=A.card := by rw [card_sdiff_of_subset sub];have h:=card_le_card sub;omega
  rw [diff,←size,pow_add,div_pow,inv_pow]
  push_cast
  field_simp

theorem marginal_sum (A : Finset G) (i : Fin L) (score : Finset G → ℝ) :
    (∑ f : A → Fin L,score (cell A f i)) =
      (L:ℝ)^A.card*Green35SidonRounding.expect A (fun _ => (L:ℝ)⁻¹) score := by
  classical
  have groups := sum_fiberwise_of_maps_to' (s:=univ) (t:=A.powerset)
    (g:=fun f : A → Fin L => cell A f i) (fun f _ => mem_powerset.mpr (cell_sub A f i)) score
  rw [←groups,Green35SidonRounding.expect,mul_sum]
  apply sum_congr rfl
  intro B hB
  simp only [sum_const,nsmul_eq_mul,cell_weight A B (mem_powerset.mp hB) i,mul_assoc]

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.cell_weight
#print axioms Green51ColouredSubbases.marginal_sum
