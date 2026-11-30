import Green53RelationProbabilityBudget
import Green53AdmissibleRadii

/-! # Choosing relation lengths and the target quotient dimension -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53GrowingRadiusCodimension Green53SectionMaskCodimension
namespace Green53SyndromeRelationSampling
open scoped Classical

def block_unit (h s : ℕ) := s/h+1
def relation_depth (h s : ℕ) := s/(h+1)^2+1
def quotient_target (K h s : ℕ) := K*(s-7*block_unit h s)
def relation_scale (K h : ℕ) := max (cap_scale K) (h*(K^2+2+2*(2^(K*(h+1)^2)+1)))

theorem block_arithmetic {h s : ℕ} (hh : 1≤h) (hs : (h+1)^2≤ s) :
    s≤h*block_unit h s ∧ (h+1)*relation_depth h s≤2*block_unit h s ∧
    (h+1)^2*relation_depth h s≥s := by
  let H := (h+1)^2
  have pos : 0<H := by dsimp [H]; positivity
  have a := Nat.mod_add_div s h
  have b := Nat.mod_lt s hh
  have c := Nat.mod_add_div s H
  have e := Nat.mod_lt s pos
  have d := Nat.div_mul_le_self s H
  have hle : h*(h+1)≤H := by dsimp [H]; nlinarith
  have first : s≤h*(s/h+1) := by nlinarith only [a,b]
  have ratio : (h+1)*(s/H)≤ s/h := (Nat.le_div_iff_mul_le hh).mpr (by
    have f := Nat.mul_le_mul_right (s/H) hle
    nlinarith only [f,d])
  have enough : h+1≤ s/h := (Nat.le_div_iff_mul_le hh).mpr (by nlinarith only [hle.trans hs])
  refine ⟨first,?_,?_⟩
  · change (h+1)*(s/H+1)≤2*(s/h+1)
    nlinarith only [ratio,enough]
  · change s≤H*(s/H+1); nlinarith only [c,e]

theorem word_budget_positive {K h s : ℕ} (hk : 0<K) (hh : 16≤h) (hs : (h+1)^2≤ s) :
    7*block_unit h s< s ∧ 0<quotient_target K h s := by
  have pos : 0<h := by omega
  have ge : 2≤ s/h := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith only [hs,Nat.zero_le (h*h)])
  have less := Nat.div_mul_le_self s h
  have prod := Nat.mul_le_mul_left (s/h) hh
  have lt : 7*block_unit h s< s := by unfold block_unit; nlinarith only [ge,less,prod]
  exact ⟨lt,Nat.mul_pos hk (Nat.sub_pos_of_lt lt)⟩

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.block_unit
#print axioms Green53SyndromeRelationSampling.relation_depth
#print axioms Green53SyndromeRelationSampling.quotient_target
#print axioms Green53SyndromeRelationSampling.relation_scale
#print axioms Green53SyndromeRelationSampling.block_arithmetic
#print axioms Green53SyndromeRelationSampling.word_budget_positive
