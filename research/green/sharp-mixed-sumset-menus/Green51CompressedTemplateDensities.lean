import Green51TemplateBudgetParameters
import Green51ClusteredTemplateSampling

/-! # The loss of mixed-sumset density under partial compression -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51SharpMixedMenus
open scoped Classical Pointwise

noncomputable def share (h : ℕ) : ℝ := 1/(2:ℝ)^h

theorem share_positive (h : ℕ) : 0< share h := by unfold share;positivity

theorem share_le_one (h : ℕ) : share h≤1 := by unfold share;exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num)

theorem compressed_density (h r : ℕ) (P : Finset (space_group h r)) (sz : P.card=marked h r) :
    ∃ A∈menu h r,((P+A).card:ℝ)/Fintype.card (space_group h r)≤ share h/16 := by
  obtain ⟨A,mem,count⟩ := compress (m:=marked h r) (l:=levels h) P sz.le
  refine ⟨A,mem,?_⟩
  have np : (0:ℝ)<Fintype.card (space_group h r) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ np).mpr
  apply (show ((P+A).card:ℝ)≤(2:ℝ)^(marked h r+r) by exact_mod_cast count).trans
  rw [parent_card,index_size]
  push_cast
  have le : (2:ℝ)^(h+4)≤2^(levels h) := pow_le_pow_right₀ (by norm_num) (by unfold levels;omega)
  rw [pow_add,pow_add,share]
  have p : (0:ℝ)<2^h := by positivity
  field_simp
  rw [pow_add] at le
  norm_num at le
  exact le

theorem remaining_density (h r : ℕ) :
    ((2^(marked h r):ℕ):ℝ)*(budget h r-marked h r:ℕ)/Fintype.card (space_group h r)=1-share h := by
  have le : marked h r≤budget h r := Nat.le_mul_of_pos_left _ (by positivity : 0<2^h)
  rw [parent_card,Nat.cast_sub le]
  unfold budget share
  push_cast
  have mp : (0:ℝ)< marked h r := by exact_mod_cast marked_positive h r
  field_simp

theorem shifted_gap (h : ℕ) :
    share h/16+(1-exp (-(1-share h)))+2*(share h/32)≤1-exp (-1)-share h/8 := by
  have p := share_positive h
  have e : (1/3:ℝ)≤exp (-1) := by
    rw [exp_neg,one_div,inv_le_inv₀ (by norm_num) (exp_pos _)]
    linarith only [exp_one_lt_d9]
  have hp := add_one_le_exp (share h)
  have ex : exp (-(1-share h))=exp (-1)*exp (share h) := by rw [←exp_add];congr 1;ring
  rw [ex]
  nlinarith only [p,mul_le_mul_of_nonneg_left hp (exp_pos (-1)).le,mul_le_mul_of_nonneg_right e p.le]

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.share
#print axioms Green51SharpMixedMenus.share_positive
#print axioms Green51SharpMixedMenus.share_le_one
#print axioms Green51SharpMixedMenus.compressed_density
#print axioms Green51SharpMixedMenus.remaining_density
#print axioms Green51SharpMixedMenus.shifted_gap
