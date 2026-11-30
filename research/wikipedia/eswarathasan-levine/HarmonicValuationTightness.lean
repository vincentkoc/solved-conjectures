import HarmonicValuationBranching

/-! # Geometric tightness for all logarithmic harmonic valuation tails -/

open Filter Finset
open scoped Topology

namespace EswarathasanLevineConjecture.ValuationLevels

theorem logMass_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0≤logMass p k ∧ logMass p k≤(prefixes p 0).card*(((p+1)/2:ℕ)/(p:ℝ))^k := by
  classical
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have card (j : ℕ) : (prefixes p j).card≤(prefixes p 0).card*((p+1)/2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (prefix_branch_bound hp j).trans
      simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_right ((p+1)/2) ih
  have term (a : ℕ) (ha : a∈prefixes p k) :
      0≤Real.log (((a+1:ℕ):ℝ)/a) ∧ Real.log (((a+1:ℕ):ℝ)/a)≤1/(p:ℝ)^k := by
    have lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
    have l : (p:ℝ)^k≤(a:ℝ) := by exact_mod_cast lo
    have ap : 0<(a:ℝ) := (pow_pos pp _).trans_le l
    have eq : (((a+1:ℕ):ℝ)/a)=1+1/(a:ℝ) := by push_cast; field_simp
    rw [eq]
    constructor
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    · calc
        _ ≤ (1+1/(a:ℝ))-1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1/(a:ℝ) := by ring
        _ ≤ _ := one_div_le_one_div_of_le (pow_pos pp _) l
  constructor
  · exact Finset.sum_nonneg fun a ha => (term a ha).1
  calc
    logMass p k ≤ ∑ _a ∈ prefixes p k, 1/(p:ℝ)^k := Finset.sum_le_sum fun a ha => (term a ha).2
    _ = ((prefixes p k).card:ℝ)/(p:ℝ)^k := by simp [div_eq_mul_inv]
    _ ≤ ((prefixes p 0).card:ℝ)*(((p+1)/2:ℕ):ℝ)^k/(p:ℝ)^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast card k) (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem logarithmic_tightness {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ => logMass p k/Real.log p) atTop (𝓝 0) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have hp' := hp.one_lt
  have r : (((p+1)/2:ℕ):ℝ)/(p:ℝ)<1 := (div_lt_one pp).mpr (by exact_mod_cast (show (p+1)/2<p by omega))
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r).const_mul ((prefixes p 0).card:ℝ)
  rw [mul_zero] at lim
  have mass : Tendsto (logMass p) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds lim (fun k => (logMass_bound hp k).1) (fun k => (logMass_bound hp k).2)
  simpa using mass.div_const (Real.log p)

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.logMass_bound
#print axioms EswarathasanLevineConjecture.ValuationLevels.logarithmic_tightness
