import CunninghamMovingPrimeMoments

/-! Counting exceptional prime seeds for many unit-root tests at once. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology OrbitMoments PrivateFactors PrimeSeedSieve
open scoped Classical
noncomputable section

def deviations (x : ℕ) (S : Finset ℕ) (a : (q : ℕ)→ZMod q) (W : ℝ) :=
  x.primesLE.filter fun p => W≤|score S (singletonTest a) p-mass S|

theorem finite_markov (x K : ℕ) (S : Finset ℕ) (a : (q : ℕ)→ZMod q) (W : ℝ) (wn : 0≤W) :
    ((deviations x S a W).card:ℝ)*W^(2*K) ≤
      ∑ p∈x.primesLE,(score S (singletonTest a) p-mass S)^(2*K) := by
  let B := deviations x S a W
  let Z := fun p => score S (singletonTest a) p-mass S
  calc
    _ = ∑ _p∈B,W^(2*K) := by simp [B]
    _ ≤ ∑ p∈B,(Z p)^(2*K) := by
      apply sum_le_sum
      intro p h
      have le := pow_le_pow_left₀ wn (mem_filter.mp h).2 (2*K)
      simpa only [Even.pow_abs (even_two.mul_right K)] using le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => Even.pow_nonneg (even_two.mul_right K) _)

theorem simultaneous_markov (bv : BombieriVinogradov) (K : ℕ) :
    ∀ᶠ x : ℕ in atTop,∀ {ι : Type} (I : Finset ι) (S : ι→Finset ℕ) (a : ι→(q : ℕ)→ZMod q)
      (W : ℝ), 0<W → (∀ i∈I,S i⊆(rootCut (4*(2*K+1)) x).primesLE) →
      (∀ i∈I,∀ q∈S i,IsUnit (a i q)) →
      (((I.biUnion fun i => deviations x (S i) (a i) W).card:ℝ)/x.primeCounting) ≤
        (I.card:ℝ)*momentConstant K*(loglogN x)^K/W^(2*K) := by
  filter_upwards [uniform_root_moment bv K,Nat.tendsto_primeCounting.eventually_gt_atTop 0] with x mom xp
  intro ι I S a W wp sub ua
  have pp : 0<(x.primeCounting:ℝ) := by exact_mod_cast xp
  let B := fun i => deviations x (S i) (a i) W
  have per (i : ι) (hi : i∈I) :
      (B i).card*W^(2*K)≤ momentConstant K*(loglogN x)^K*x.primeCounting :=
    (finite_markov x K (S i) (a i) W wp.le).trans ((div_le_iff₀ pp).mp (mom _ (sub i hi) _ (ua i hi)))
  have tot := sum_le_sum per
  rw [←sum_mul,sum_const,nsmul_eq_mul] at tot
  have cards : ((I.biUnion B).card:ℝ)≤∑ i∈I,((B i).card:ℝ) := by exact_mod_cast card_biUnion_le
  apply (le_div_iff₀ (pow_pos wp _)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ pp]
  exact ((mul_le_mul_of_nonneg_right cards (by positivity)).trans tot).trans_eq (by ring)

#print axioms simultaneous_markov
end
end CunninghamChain.OrbitConcentration
