import Erdos34WeightedProductValues

/-! A single prime coordinate loses a fixed fraction of its reciprocal in
the normalized weighted product bound. -/

open Finset Erdos34WeightedProductValues

namespace Erdos34PrimeWeightFactors

noncomputable def localWeight (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℝ :=
  if x=0 then 4/3 else 1

theorem positive (p : ℕ) [Fact p.Prime] (x : ZMod p) : 0<localWeight p x := by
  unfold localWeight; split <;> norm_num

theorem single (p : ℕ) [Fact p.Prime] : ∑ x,localWeight p x=(p:ℝ)+1/3 := by
  have eq (x : ZMod p) : localWeight p x=1+(if x=0 then 1/3 else 0 : ℝ) := by
    by_cases h : x=0 <;> norm_num [localWeight,h]
  simp [eq,sum_add_distrib,ZMod.card]

theorem fibre (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ∑ y,(localWeight p (x*y))⁻¹=(p:ℝ)-1/4 + (if x=0 then (1-p:ℝ)/4 else 0) := by
  by_cases h : x=0
  · subst x
    simp [localWeight,ZMod.card]
    ring
  · have eq (y : ZMod p) : (localWeight p (x*y))⁻¹=1-(if y=0 then 1/4 else 0 : ℝ) := by
      by_cases hy : y=0 <;> norm_num [localWeight,h,hy]
    simp [eq,sum_sub_distrib,ZMod.card,h]

theorem local_capacity (p : ℕ) [Fact p.Prime] :
    capacity (localWeight p)=((p:ℝ)+1/3)*(p^2-p/2+1/4) := by
  unfold capacity
  rw [single]
  simp only [fibre,sum_add_distrib,sum_const,nsmul_eq_mul,Finset.card_univ,ZMod.card]
  congr 1
  simp
  ring

theorem decay (p : ℕ) [Fact p.Prime] :
    capacity (localWeight p) ≤ (p:ℝ)^3*Real.exp (-(1/(p:ℝ))/12) := by
  have hp : (2:ℝ)≤p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hq : (0:ℝ)<p := by linarith
  have cross : (p:ℝ)^3*(1-1/p/12) = p^3-p^2/12 := by field_simp
  calc
    _ ≤ (p:ℝ)^3-p^2/12 := by rw [local_capacity]; nlinarith [sq_nonneg ((p:ℝ)-2)]
    _ = _ := cross.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-(1/(p:ℝ))/12)])
      (by positivity)

end Erdos34PrimeWeightFactors
