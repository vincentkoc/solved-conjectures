import WoodallSampleDeviations

/-! # Normal order and prime-index exceptions in the pinned Woodall sequence -/

open Finset Real Filter
open scoped Topology
namespace WoodallPrimes.ResidueDistribution

/-- The translation may vary arbitrarily with the sample length. -/
theorem normal_order {D : ℕ} (hD : 0 < D) (A : ℕ → ℕ) (hA : ∀ N, 0 < A N)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (((range N).filter fun i =>
      ε ≤ |(((WieferichPrime.BaseDensity.cut N).primesLE.filter
        (· ∣ (D*i+A N)*2^(D*i+A N)-1)).card:ℝ)/log (log N)-1|).card:ℝ)/N) atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ => ((exceptions D (A N) N ε).card:ℝ)/N) atTop (𝓝 0)
  have ll : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (g := fun N : ℕ => (8/ε^2)/log (log N))
    (Eventually.of_forall fun N => by positivity) ?_ (tendsto_const_nhds.div_atTop ll)
  filter_upwards [eventually_ge_atTop 16,ll.eventually_ge_atTop (meanError D+5),
    ll.eventually_ge_atTop (2*(meanError D+((2*D).primeFactors.card:ℝ))/ε)] with N hn hs hc
  exact exception_bound hD (hA N) hn hε hs (by simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hc)

theorem small_le_all (Y : ℕ) {n : ℕ} (hn : 0 < n) :
    smallCount Y n ≤ (woodall n).primeFactors.card := by
  have hbase : 2 ≤ 2^n := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ n from hn)
  have hval := Nat.mul_le_mul (show 1 ≤ n from hn) hbase
  apply card_le_card
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,hd,by unfold woodall;omega⟩

/-- A one-sided estimate for the full number of distinct prime factors. -/
theorem few_all_bound {D A N : ℕ} (hD : 0 < D) (hA : 0 < A) (hN : 16 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hsize : meanError D+5 ≤ log (log N))
    (hscale : 2*(meanError D+((2*D).primeFactors.card:ℝ)) ≤ ε*log (log N)) :
    (((range N).filter fun i => (((D*i+A)*2^(D*i+A)-1).primeFactors.card:ℝ)
      ≤ (1-ε)*log (log N)).card:ℝ)/N ≤ (8/ε^2)/log (log N) := by
  let L := log (log (N:ℝ))
  have h0 := (abs_nonneg _).trans (cutoff_mass hD hN)
  have pos : 0 < L := by change _ ≤ L at hsize; linarith
  apply le_trans _ (exception_bound hD hA hN hε hsize hscale)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hfew⟩ := mem_filter.mp hi
  apply mem_filter.mpr ⟨hi,?_⟩
  let x := D*i+A
  let Y := WieferichPrime.BaseDensity.cut N
  change ((woodall x).primeFactors.card:ℝ) ≤ (1-ε)*L at hfew
  change ε ≤ |(smallCount Y x:ℝ)/L-1|
  rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,le_div_iff₀ pos]
  have hs : (smallCount Y x:ℝ) ≤ (woodall x).primeFactors.card :=
    by exact_mod_cast small_le_all Y (n:=x) (by dsimp [x]; omega)
  linarith only [hfew,hs,neg_abs_le ((smallCount Y x:ℝ)-L)]

/-- The canonical conjunction defining the open set of Woodall prime indices. -/
theorem prime_index_bound {D A N : ℕ} (hD : 0 < D) (hA : 0 < A) (hN : 16 ≤ N)
    (hsize : meanError D+5 ≤ log (log N))
    (hscale : 4*(meanError D+((2*D).primeFactors.card:ℝ)) ≤ log (log N)) :
    (((range N).filter fun i => 1 < D*i+A ∧ ((D*i+A)*2^(D*i+A)-1).Prime).card:ℝ)/N ≤
      32/log (log N) := by
  have h0 := (abs_nonneg _).trans (cutoff_mass hD hN)
  have h := few_all_bound hD hA hN (ε:=1/2) (by norm_num) hsize (by linarith only [hscale])
  norm_num at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro i hi
  obtain ⟨hi,_,hp⟩ := mem_filter.mp hi
  apply mem_filter.mpr ⟨hi,?_⟩
  rw [Nat.Prime.primeFactors hp]
  simp only [card_singleton,Nat.cast_one]
  linarith

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.normal_order
#print axioms WoodallPrimes.ResidueDistribution.small_le_all
#print axioms WoodallPrimes.ResidueDistribution.few_all_bound
#print axioms WoodallPrimes.ResidueDistribution.prime_index_bound
