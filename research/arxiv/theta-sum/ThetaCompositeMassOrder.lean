import ThetaNegativePeakScales
import ThetaCompositeFactorThreshold

/-! An elementary maximal-order upper bound for the normalized gcd contribution. -/
namespace Arxiv.«2501.03234».ThetaCompositeMassOrder
open Filter Finset Real ThetaCompositeFourier ThetaNegativeRunBudget ThetaNegativePeakScales
open scoped Topology
noncomputable section

private theorem pow_budget (k : ℕ) : (1:ℝ)+k≤(2:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ,Nat.cast_succ];linarith only [ih,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)]

theorem log_bound {n : ℕ} (hn : 1<n) {y : ℝ} (hy : 1<y) :
    log ((gcdMass n:ℝ)/n)≤(y+1)*log (1+log n/log 2)+(log 2/log y)*log n := by
  classical
  let e (p : ℕ) : ℝ := n.factorization p
  let g (p : ℕ) := 1+e p*(1-1/(p:ℝ))
  have E : ∑ p∈n.primeFactors,e p*log p=log n := by rw [Real.log_nat_eq_sum_factorization n,Finsupp.sum];rfl
  have he : (gcdMass n:ℝ)/n=∏ p∈n.primeFactors,g p := by
    simpa only [pow_one,Nat.cast_one,one_mul,g,e] using gcdMass_power_product (by omega : n≠0) 1
  have hp (p : ℕ) (h : p∈n.primeFactors) : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have pos (p : ℕ) (h : p∈n.primeFactors) : 0<g p := by
    have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (hp p h)
    have h₂ : 0≤1-1/(p:ℝ) := by linarith
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) h₂)
  have hlog : 0<log (2:ℝ) := by positivity
  have hylog := log_pos hy
  have hnlog : 0≤log (n:ℝ) := log_nonneg (by exact_mod_cast hn.le)
  let A := log (1+log n/log 2)
  have hA : 0≤A := log_nonneg (le_add_of_nonneg_right (div_nonneg hnlog hlog.le))
  have gb (p : ℕ) : g p≤1+e p := by
    dsimp only [g];have hh : 0≤(1/(p:ℝ)) := by positivity
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n.factorization p)) hh,show (n.factorization p:ℝ)=e p from rfl]
  have hpwise (p : ℕ) (h : p∈n.primeFactors) : log (g p)≤(if (p:ℝ)<y then A else 0)+(log 2/log y)*(e p*log p) := by
    have hep : 0≤e p := Nat.cast_nonneg _
    have heg := log_le_log (pos p h) (gb p)
    by_cases hs : (p:ℝ)<y
    · rw [if_pos hs];apply le_add_of_le_of_nonneg _ (mul_nonneg (div_nonneg hlog.le hylog.le) (mul_nonneg hep (log_nonneg (le_trans (by norm_num) (hp p h)))))
      apply heg.trans;apply log_le_log (by positivity)
      apply add_le_add_right
      rw [le_div_iff₀ hlog,←E]
      apply le_trans (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (hp p h)) hep)
      exact single_le_sum (f:=fun i => e i*log i) (fun i hi => mul_nonneg (Nat.cast_nonneg _) (log_nonneg (le_trans (by norm_num) (hp i hi)))) h
    · rw [if_neg hs,zero_add]
      have hh := (log_le_log (by positivity : 0<(1:ℝ)+n.factorization p) (pow_budget (n.factorization p)))
      rw [log_pow] at hh
      apply (heg.trans hh).trans
      have hl := log_le_log (by linarith : 0<y) (le_of_not_gt hs)
      rw [div_mul_eq_mul_div,le_div_iff₀ hylog]
      nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hep hlog.le),show (n.factorization p:ℝ)=e p from rfl]
  let s := n.primeFactors.filter (fun p : ℕ => (p:ℝ)<y)
  have hcard : (s.card:ℝ)≤y+1 := by
    have sub : s⊆range ⌈y⌉₊ := by
      intro p hp;apply mem_range.mpr
      exact_mod_cast ((mem_filter.mp hp).2.trans_le (Nat.le_ceil y))
    have hh := card_le_card sub;rw [card_range] at hh
    exact (show (s.card:ℝ)≤⌈y⌉₊ by exact_mod_cast hh).trans (Nat.ceil_lt_add_one (by linarith)).le
  rw [he,log_prod (fun p hp => (pos p hp).ne')]
  apply (sum_le_sum hpwise).trans
  rw [sum_add_distrib,←mul_sum,E,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hA) _

#print axioms log_bound
end
end Arxiv.«2501.03234».ThetaCompositeMassOrder
