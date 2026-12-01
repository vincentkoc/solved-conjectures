import CunninghamJonesDyadicEvaluations
import Mathlib.Analysis.Normed.Field.Krasner

/-! Distinct roots of an odd binomial over the dyadic closure have
distance equal to their common norm. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open JonesFactorCounting Finset Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem odd_norm {e : ℕ} (odd : Odd e) : ‖(e:Dyadic)‖=1 := by
  have a := int_norm (e:ℤ)
  push_cast at a
  exact a.trans (Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr odd))

theorem power_close {u : Dyadic} (near : ‖u-1‖<1) (j : ℕ) : ‖u^j-1‖<1 := by
  have small : ‖u‖ ≤ 1 := by
    calc ‖u‖ = ‖(u-1)+1‖ := by rw [sub_add_cancel]
         _ ≤ max ‖u-1‖ ‖(1:Dyadic)‖ := IsUltrametricDist.norm_add_le_max ..
         _ ≤ 1 := max_le near.le (by simp)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show u^(j+1)-1=u*(u^j-1)+(u-1) by ring]
    apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
    rw [max_lt_iff,norm_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) small).trans_lt ih,near⟩

theorem geometric_close {u : Dyadic} (near : ‖u-1‖<1) (e : ℕ) :
    ‖(∑ i∈range e,u^i)-(e:Dyadic)‖<1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,Nat.cast_succ,show (∑ i∈range e,u^i)+u^e-((e:Dyadic)+1)=
      ((∑ i∈range e,u^i)-e)+(u^e-1) by ring]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih (power_close near e))

theorem tame_unit {u : Dyadic} {e : ℕ} (odd : Odd e) (pow : u^e=1)
    (near : ‖u-1‖<1) : u=1 := by
  by_contra ne
  have hmul := geom_sum_mul u e
  rw [pow,sub_self,mul_eq_zero] at hmul
  have zero := hmul.resolve_right (sub_ne_zero.mpr ne)
  have h := geometric_close near e
  rw [zero,zero_sub,norm_neg,odd_norm odd] at h
  exact (lt_irrefl 1) h

theorem separated {e : ℕ} (odd : Odd e) {x y : Dyadic} (ny : y≠0)
    (same : x^e=y^e) (ne : x≠y) : ‖y‖≤‖x-y‖ := by
  by_contra! small
  have eq : (x/y)^e=1 := by rw [div_pow,same,div_self (pow_ne_zero _ ny)]
  have u : x/y=1 := tame_unit odd eq (by
    rw [div_sub_one ny,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr ny)).mpr small)
  exact ne ((div_eq_one_iff_eq ny).mp u)

#print axioms separated
end
end CunninghamChain.JonesFactorCounting.TameFields
