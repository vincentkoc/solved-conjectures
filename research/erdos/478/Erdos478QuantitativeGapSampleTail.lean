import Erdos478EvenGapBlockConcentration

/-! A quantitative lower tail for each finite even-gap sample, allowing other
exceptional prime events to depend on the number of blocks sampled. -/
namespace Erdos478.EvenGapBlocks
open Finset RootMoments Filter Topology
open scoped Classical
noncomputable section

def lowSample (n : ℕ) (L : ℝ) (p : ℕ) : ℝ := if totalSample n p≤L then 1 else 0

theorem low_sample_bound (A : PrimeAverage) (n X : ℕ) {L : ℝ} (h : L≤n) :
    ((n:ℝ)-L)^2*A.avg X (lowSample n L) ≤ A.avg X (majorant n) := by
  have z := A.mono X (a:=((n:ℝ)-L)^2 • lowSample n L) (b:=majorant n) (by
    intro p prime
    have v := variance_bound n p prime
    by_cases small : totalSample n p≤L
    · simp only [Pi.smul_apply,smul_eq_mul,lowSample,if_pos small,mul_one]
      have ord : (n:ℝ)-L≤expected n-totalSample n p := by linarith [expected_ge n]
      have sq := mul_self_le_mul_self (sub_nonneg.mpr h) ord
      exact le_trans (by nlinarith only [sq]) v
    · simpa [lowSample,small] using (sq_nonneg _).trans v)
  simpa only [map_smul,smul_eq_mul] using z

theorem small_sample_fraction (A : PrimeAverage) {L ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∀ᶠ X : ℕ in atTop, A.avg X (lowSample n L)<ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*L) (100/ε))
  have upperL := (le_max_left ..).trans_lt hn
  have eps := (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt hn)
  have npos : (0:ℝ)<n := (div_pos (by norm_num : (0:ℝ)<100) hε).trans ((le_max_right ..).trans_lt hn)
  have lim : (∑ i∈range n, blockLimit i)≤24*(n:ℝ) := by
    simpa [mul_comm] using sum_le_sum (s:=range n) (fun i _ => limit_le i)
  refine ⟨n,?_⟩
  filter_upwards [(variance_limit A n).eventually_lt_const (show (∑ i∈range n,blockLimit i)<25*n by linarith)] with X small
  have h := (low_sample_bound A n X (L:=L) (by linarith)).trans_lt small
  have sq : ((n:ℝ)/2)^2≤((n:ℝ)-L)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have scale := mul_le_mul_of_nonneg_right sq hε.le
  have margin := mul_lt_mul_of_pos_left eps npos
  by_contra! large
  have lower := mul_le_mul_of_nonneg_left large (sq_nonneg ((n:ℝ)-L))
  nlinarith only [h,scale,margin,lower]

#print axioms low_sample_bound
#print axioms small_sample_fraction
end
end Erdos478.EvenGapBlocks
