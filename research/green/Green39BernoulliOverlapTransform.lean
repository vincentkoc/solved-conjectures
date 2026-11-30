import Green39TemplateLossProfile

/-! # Bernoulli weighting of the prime cyclic overlap profile -/

open Finset Green39PrimeBinomialProfile Green39PairedAvoidanceCounts Green39TemplateLossProfile
open scoped Pointwise

namespace Green39BernoulliOverlapTransform

private theorem series (u : ℝ) {m t : ℕ} (fit : m ≤ t) :
    (∑ l∈range (t+1),u^l*(m.choose l:ℝ))=(1+u)^m := by
  have base : (∑ l∈range (m+1),u^l*(m.choose l:ℝ))=(1+u)^m := by
    rw [add_comm 1 u,add_pow]
    simp
  rw [←base]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ fit))
  · intro i hi
    have gt : m < i := by have h := (mem_sdiff.mp hi).2;simp at h;omega
    simp [Nat.choose_eq_zero_of_lt gt]
  · intro i _;rfl

private theorem positive (u : ℝ) {m t : ℕ} (fit : m ≤ t) :
    (∑ l∈range t,u^(l+1)*(m.choose (l+1):ℝ))=(1+u)^m-1 := by
  have h := series u fit
  rw [sum_range_succ'] at h
  simpa using (eq_sub_of_add_eq (by simpa using h :
    (∑ l∈range t,u^(l+1)*(m.choose (l+1):ℝ))+1=(1+u)^m))

private theorem overlap_coeff {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p))
    (fit : 2*T.card ≤ p) (l : ℕ) :
    (∑ z : ZMod p, (T.addConvolution (-T) z).choose (l+1)) ≤
      T.card.choose (l+1)+2*T.card.choose (l+2) := by
  have a := binomial hp T fit 0 (l+1)
  have b := triangle_bound 0 T.card (l+1)
  simpa using (show (∑ z : ZMod p, (0+T.addConvolution (-T) z).choose (l+1)) ≤ _ from
    a.trans (by simpa using b))

theorem transform {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p))
    (fit : 2*T.card ≤ p) {u : ℝ} (up : 0 < u) :
    ∑ z : ZMod p, ((1+u)^(T.addConvolution (-T) z)-1) ≤
      ((1+u)^T.card-1)*(1+2/u) := by
  let t := T.card
  let h := fun z : ZMod p => T.addConvolution (-T) z
  have he (z : ZMod p) : h z ≤ t := Finset.addConvolution_le_card_left
  have coeff (l : ℕ) : (∑ z : ZMod p,((h z).choose (l+1):ℝ)) ≤ (t.choose (l+1):ℝ)+2*t.choose (l+2) := by
    exact_mod_cast overlap_coeff hp T fit l
  have series1 := positive u (le_refl t)
  have extra : u*(∑ l∈range t,u^(l+1)*(t.choose (l+2):ℝ)) ≤ (1+u)^t-1 := by
    rw [mul_sum,←positive u (show t ≤ t+1 by omega),sum_range_succ']
    have same : (∑ l∈range t,u*(u^(l+1)*(t.choose (l+2):ℝ))) =
        ∑ l∈range t,u^(l+1+1)*(t.choose (l+1+1):ℝ) := by
      apply sum_congr rfl;intro l _;rw [pow_succ u (l+1)];ring
    rw [same]
    exact le_add_of_nonneg_right (by positivity)
  calc
    _ = ∑ z : ZMod p, ∑ l∈range t, u^(l+1)*((h z).choose (l+1):ℝ) :=
      sum_congr rfl fun z _ => (positive u (he z)).symm
    _ = ∑ l∈range t,u^(l+1)*∑ z : ZMod p,((h z).choose (l+1):ℝ) := by rw [sum_comm];simp_rw [mul_sum]
    _ ≤ ∑ l∈range t,u^(l+1)*((t.choose (l+1):ℝ)+2*t.choose (l+2)) :=
      sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (coeff l) (pow_nonneg up.le _)
    _ = ((1+u)^t-1)+2*∑ l∈range t,u^(l+1)*(t.choose (l+2):ℝ) := by
      simp_rw [mul_add,show ∀ l : ℕ,u^(l+1)*(2*(t.choose (l+2):ℝ))=2*(u^(l+1)*(t.choose (l+2):ℝ)) by intro l;ring]
      rw [sum_add_distrib,series1,mul_sum]
    _ ≤ _ := by
      change _ ≤ ((1+u)^t-1)*(1+2/u)
      have ex := (le_div_iff₀ up).mpr (show (∑ l∈range t,u^(l+1)*(t.choose (l+2):ℝ))*u ≤ (1+u)^t-1 from (mul_comm ..).le.trans extra)
      calc
        _ ≤ ((1+u)^t-1)+2*(((1+u)^t-1)/u) := by linarith only [ex]
        _ = _ := by ring

#print axioms transform

end Green39BernoulliOverlapTransform
