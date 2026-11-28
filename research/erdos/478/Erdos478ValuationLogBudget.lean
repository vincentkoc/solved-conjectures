import Erdos478PrimeSpacingBudget

/-! # Valuation-weighted logarithmic cost of the window certificate -/
namespace Erdos478.PrimeSpacing
open Real Finset
open scoped Classical
noncomputable section

/-- The logarithmic budget accounts for multiplicities of the prime factors. -/
theorem valuation_log_le (B : Finset ℕ) (N : ℕ) :
    ∑ p∈B, (N.factorization p:ℝ)*log p ≤ log N := by
  classical
  rw [log_nat_eq_sum_factorization,Finsupp.sum]
  let s := N.factorization.support
  let w (p : ℕ) := (N.factorization p:ℝ)*log p
  have nz (p : ℕ) : 0≤w p := by
    by_cases h : p=0
    · simp [w,h]
    · exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
  change ∑ p∈B,w p≤∑ p∈s,w p
  calc _=∑ p∈B∩s,w p := by
          symm
          apply sum_subset inter_subset_left
          intro p hp miss
          have z : N.factorization p=0 := by
            by_contra ne
            exact miss (mem_inter.mpr ⟨hp,Finsupp.mem_support_iff.mpr ne⟩)
          simp [w,z]
       _≤_ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => nz p

theorem log_certificate_le (K S : ℕ) : log (certificate K S)≤budget K S := by
  have h : (certificate K S:ℝ)≤((S+K+2 : ℕ):ℝ)^((S+1)*K^4) := by exact_mod_cast certificate_bound K S
  simpa only [budget,Real.log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
    Real.log_le_log (Nat.cast_pos.mpr (certificate_pos K S)) h

def weight (p h : ℕ) : ℝ := ((certificate (2*h) (2*h)).factorization p:ℝ)/(h:ℝ)^5

theorem weight_nonneg (p h : ℕ) : 0≤weight p h := by unfold weight; positivity

/-- Normalization by h⁵ leaves only a logarithm for a dyadic span bin. -/
theorem bin_budget (B : Finset ℕ) {h : ℕ} (hh : 0<h) :
    ∑ p∈B, weight p h*log p ≤ 48*log (4*(h:ℝ)+2) := by
  have pos : (0:ℝ)<h := by exact_mod_cast hh
  have one : (1:ℝ)≤h := by exact_mod_cast hh
  have val := (valuation_log_le B (certificate (2*h) (2*h))).trans (log_certificate_le _ _)
  have per (p : ℕ) : weight p h*log p=((certificate (2*h) (2*h)).factorization p*log (p:ℝ))/(h:ℝ)^5 := by
    unfold weight;ring
  simp_rw [per]
  rw [←sum_div,(div_le_iff₀ (by positivity))]
  unfold budget at val
  push_cast at val
  have e : 2*(h:ℝ)+2*h+2=4*h+2 := by ring
  rw [e] at val
  apply val.trans
  have w : (2*(h:ℝ)+1)*(2*h)^4≤48*h^5 := by nlinarith only [mul_nonneg (sub_nonneg.mpr one) (pow_nonneg pos.le 4)]
  have ll : 0≤log (4*(h:ℝ)+2) := log_nonneg (by linarith)
  linarith only [mul_le_mul_of_nonneg_right w ll]

#print axioms valuation_log_le
#print axioms log_certificate_le
#print axioms weight
#print axioms weight_nonneg
#print axioms bin_budget
end
end Erdos478.PrimeSpacing
