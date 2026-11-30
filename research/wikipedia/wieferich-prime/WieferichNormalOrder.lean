import WieferichCutoff

/-! Normal order of the number of fourth-root-small Wieferich primes, with the base varying. -/
namespace WieferichPrime.BaseDensity
open Finset Real Filter
open scoped Topology

noncomputable def exceptions (A N : ℕ) (ε : ℝ) := (Ico (A+1) (A+1+N)).filter fun a =>
  ε ≤ |(number (cut N).primesLE a:ℝ)/log (log N)-1|

theorem exception_bound (A : ℕ) {N : ℕ} (hN : 16 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hsize : errorConstant + 5 ≤ log (log N))
    (hscale : 2*errorConstant ≤ ε*log (log N)) :
    ((exceptions A N ε).card:ℝ) / N ≤ (8/ε^2) / log (log N) := by
  let L := log (log (N:ℝ))
  let S := (cut N).primesLE
  have K : 0 ≤ errorConstant := by
    unfold errorConstant
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 12)]
  have pos : 0 < L := by change _ ≤ L at hsize; linarith
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have m := cut_mean hN
  change |mass S-L| ≤ errorConstant at m
  have comparison : exceptions A N ε ⊆ deviations A N S (ε*L/2) := by
    intro a ha
    have ⟨mem,h⟩ := mem_filter.mp ha
    apply mem_filter.mpr ⟨mem,?_⟩
    change ε ≤ |(number S a:ℝ)/L - 1| at h
    rw [div_sub_one pos.ne', abs_div, abs_of_pos pos, le_div_iff₀ pos] at h
    have tri : |(number S a:ℝ)-L| ≤ |(number S a:ℝ)-mass S| + |mass S-L| :=
      abs_sub_le _ _ _
    change 2*errorConstant ≤ ε*L at hscale
    linarith
  have hcard : ((exceptions A N ε).card:ℝ) ≤ (deviations A N S (ε*L/2)).card :=
    by exact_mod_cast card_le_card comparison
  have card_scaled := mul_le_mul_of_nonneg_right hcard (sq_nonneg (ε*L/2))
  have v := cut_variance (show 1 ≤ N by omega) A (D:=ε*L/2) (by positivity)
  have mu : mass S+5 ≤ 2*L := by
    change errorConstant+5 ≤ L at hsize
    linarith [(abs_le.mp m).2]
  have rhs := mul_le_mul_of_nonneg_left mu npos.le
  have b : ((exceptions A N ε).card:ℝ)*(ε*L/2)^2 ≤ (N:ℝ)*(2*L) :=
    (card_scaled.trans v).trans rhs
  change _ ≤ (8/ε^2)/L
  rw [div_le_div_iff₀ npos pos,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hε)]
  apply le_of_mul_le_mul_right (a:=L) _ pos
  nlinarith only [b]

theorem normal_order (A : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (((Ico (A N+1) (A N+1+N)).filter fun a =>
        ε ≤ |(((cut N).primesLE.filter (IsWieferichPrimeBase a)).card:ℝ)/log (log N)-1|).card:ℝ) / N)
      atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ => ((exceptions (A N) N ε).card:ℝ)/N) atTop (𝓝 0)
  have ll : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (g := fun N : ℕ => (8/ε^2)/log (log N)) (Eventually.of_forall fun N => by positivity) ?_ (tendsto_const_nhds.div_atTop ll)
  filter_upwards [eventually_ge_atTop 16, ll.eventually_ge_atTop (errorConstant+5),
    ll.eventually_ge_atTop (2*errorConstant/ε)] with N hn hs hscale
  exact exception_bound (A N) hn hε hs (by simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hscale)

#print axioms WieferichPrime.BaseDensity.exception_bound
#print axioms WieferichPrime.BaseDensity.normal_order
end WieferichPrime.BaseDensity
