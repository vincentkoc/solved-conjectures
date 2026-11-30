import WoodallScoreVariance
import WieferichCutoff
import Mathlib.Analysis.PSeries

/-! # Mean and variance for primes through the fourth root of the sample length -/

open Finset Real
namespace WoodallPrimes.ResidueDistribution

def eligible (D Y : ℕ) := Y.primesLE.filter fun p => (2*D).Coprime p

noncomputable def meanError (D : ℕ) : ℝ :=
  WieferichPrime.BaseDensity.errorConstant + (∑' n : ℕ, 1/(n:ℝ)^2) + (2*D).primeFactors.card

theorem removing_stride {D : ℕ} (hD : 0 < D) (Y : ℕ) :
    Y.primesLE \ eligible D Y ⊆ (2*D).primeFactors := by
  intro p hp
  obtain ⟨hp,hne⟩ := mem_sdiff.mp hp
  have pp := (Nat.mem_primesLE.mp hp).2
  have hc : ¬(2*D).Coprime p := fun h => hne (mem_filter.mpr ⟨hp,h⟩)
  exact Nat.mem_primeFactors.mpr ⟨pp,by
    by_contra hn
    exact hc ((pp.coprime_iff_not_dvd.mpr hn).symm),by positivity⟩

theorem cutoff_mass {D N : ℕ} (hD : 0 < D) (hN : 16 ≤ N) :
    |mass (eligible D (WieferichPrime.BaseDensity.cut N))-Real.log (Real.log N)| ≤ meanError D := by
  let Y := WieferichPrime.BaseDensity.cut N
  let S := Y.primesLE
  let E := eligible D Y
  have hES : E ⊆ S := filter_subset _ _
  have hw : mass S - WieferichPrime.BaseDensity.mass S =
      ∑ p ∈ S, 1/(p:ℝ)^2 := by
    unfold mass WieferichPrime.BaseDensity.mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have prime := (Nat.mem_primesLE.mp hp).2
    rw [WieferichPrime.BaseDensity.weight_eq prime]
    have hn : (p:ℝ) ≠ 0 := by exact_mod_cast prime.ne_zero
    field_simp
    ring
  have hsumm : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  have hsum := hsumm.sum_le_tsum S (fun p _ => by positivity)
  have hnon : 0 ≤ ∑ p ∈ S, 1/(p:ℝ)^2 := by positivity
  have hd : mass S-mass E=mass (S \ E) := by
    unfold mass
    linarith only [Finset.sum_sdiff hES (f:=fun p : ℕ => 1/(p:ℝ))]
  have hd0 : 0 ≤ mass (S \ E) := by unfold mass; positivity
  have hd1 : mass (S \ E) ≤ ((2*D).primeFactors.card:ℝ) := calc
    _ ≤ ∑ p ∈ S \ E, (1:ℝ) := by
      apply sum_le_sum
      intro p hp
      have pp := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
      exact (div_le_one (by exact_mod_cast pp.pos : 0 < (p:ℝ))).mpr (by exact_mod_cast pp.one_le)
    _ = ((S \ E).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card (removing_stride hD Y)
  have h := abs_le.mp (WieferichPrime.BaseDensity.cut_mean hN)
  change -_ ≤ WieferichPrime.BaseDensity.mass S-_ ∧ WieferichPrime.BaseDensity.mass S-_ ≤ _ at h
  change |mass E-_| ≤ _
  unfold meanError
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem cutoff_cost (D N : ℕ) :
    (cost (eligible D (WieferichPrime.BaseDensity.cut N)))^2 ≤ N := by
  let Y := WieferichPrime.BaseDensity.cut N
  let S := eligible D Y
  have hs : S ⊆ Icc 1 Y := by
    intro p hp
    have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨h.2.one_le,h.1⟩
  have hcard : (S.card:ℝ) ≤ Y := by
    exact_mod_cast (show S.card ≤ Y by simpa using card_le_card hs)
  have hcost : cost S ≤ (Y:ℝ)^2 := calc
    _ ≤ ∑ _p ∈ S,(Y:ℝ) := sum_le_sum fun p hp => by exact_mod_cast (mem_Icc.mp (hs hp)).2
    _ = (S.card:ℝ)*Y := by simp
    _ ≤ _ := by rw [pow_two];exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have h0 : 0 ≤ cost S := by unfold cost; positivity
  have hpow := pow_le_pow_left₀ h0 hcost 2
  rw [← pow_mul] at hpow
  exact hpow.trans (by exact_mod_cast (WieferichPrime.BaseDensity.cut_bounds N).1)

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.removing_stride
#print axioms WoodallPrimes.ResidueDistribution.cutoff_mass
#print axioms WoodallPrimes.ResidueDistribution.cutoff_cost
