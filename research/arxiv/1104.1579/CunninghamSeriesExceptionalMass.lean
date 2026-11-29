import CunninghamSeriesOrderTerms

/-! Beyond the square of the prefix length, the exceptional linear terms
have reciprocal mass tending to zero. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real BatemanHornConjecture

theorem exceptional_linear {k : ℕ} (hk : 2≤k) (Q : Finset ℕ)
    (hQ : ∀ p∈Q,p.Prime ∧ k^2<p) :
    (∑ p∈Q,linear k p) ≤ (k:ℝ)*log 2/log k := by
  let E := Q.filter fun p => rootCount k p < k
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have lk := Real.log_pos (by exact_mod_cast (by omega : 1<k) : (1:ℝ)<k)
  have same : (∑ p∈Q,linear k p)=∑ p∈E,linear k p := by
    symm
    apply sum_subset (filter_subset ..)
    intro p hp he
    have le := (roots_bounds hk (hQ p hp).1).2
    have eq : rootCount k p=k := by
      change rootCount k p≤k at le
      by_contra! ne
      exact he (mem_filter.mpr ⟨hp,lt_of_le_of_ne le ne⟩)
    simp [linear,eq]
  have det := small_order_prime_log_sum k E (by
    intro p he
    obtain ⟨hq,e⟩ := mem_filter.mp he
    obtain ⟨prime,big⟩ := hQ p hq
    have odd : 2<p := by nlinarith
    let : Fact p.Prime := ⟨prime⟩
    change OmegaP (chainForms 1 k) p<k at e
    rw [chainForms_omega_odd k p odd] at e
    exact ⟨prime,odd,by omega⟩)
  have point (p : ℕ) (he : p∈E) :
      linear k p*log k ≤ (k:ℝ)*log p/(k:ℝ)^2 := by
    obtain ⟨prime,big⟩ := hQ p (mem_filter.mp he).1
    have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have ksq : (k:ℝ)^2≤p := by exact_mod_cast big.le
    have le : (k:ℝ)≤p := by exact_mod_cast (show k≤p by nlinarith)
    have hp := Real.log_le_log kp le
    have num : ((k:ℝ)-rootCount k p)/p≤(k:ℝ)/p := by
      apply div_le_div_of_nonneg_right _ pp.le
      exact sub_le_self _ (by positivity)
    calc
      _ ≤ (k:ℝ)/p*log k := mul_le_mul_of_nonneg_right num lk.le
      _ ≤ (k:ℝ)/(k:ℝ)^2*log p := mul_le_mul
        (div_le_div_of_nonneg_left kp.le (by positivity) ksq) hp lk.le (by positivity)
      _ = _ := by ring
  rw [same,le_div_iff₀ lk,sum_mul]
  have cap := sum_le_sum point
  rw [←sum_div,←mul_sum] at cap
  exact cap.trans ((div_le_iff₀ (sq_pos_of_pos kp)).mpr (by
    have h := mul_le_mul_of_nonneg_left det kp.le
    linarith only [show (k:ℝ)*(k^2*log 2)=(k*log 2)*k^2 by ring,h]))

#print axioms exceptional_linear
end CunninghamChain.SeriesDeficit
