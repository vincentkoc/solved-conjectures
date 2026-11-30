import HosoyaOddCoindexTestMass
import HosoyaLargerSieveInequality
import HosoyaRecurrentResidueClasses

/-! The larger-sieve denominator dominates any fixed multiple of the logarithmic testing cutoff. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset Filter Real Erdos478.RootMoments
open scoped Topology Classical
noncomputable section

theorem mass_dominates (Q : ℕ) :
    mean Q (fun p => (indexWeight p:ℝ))≤8*(testMass capacity Q/log Q) := by
  have term (p : ℕ) (pr : p.Prime) :
      (indexWeight p:ℝ)*log p/p ≤ 8*(log p/capacity p) := by
    have pc : (0:ℝ)<capacity p := by exact_mod_cast capacity_pos pr
    have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
    have bound : (indexWeight p:ℝ)/(p:ℝ)≤8/capacity p := by
      apply (div_le_div_iff₀ pp pc).mpr
      have b : (capacity p:ℝ)*indexWeight p≤8*p := by exact_mod_cast capacity_cost pr
      linarith only [b,mul_comm (capacity p:ℝ) (indexWeight p:ℝ)]
    calc
      _ = (indexWeight p/p:ℝ)*log p := by ring
      _ ≤ (8/capacity p)*log p := mul_le_mul_of_nonneg_right bound (log_natCast_nonneg _)
      _ = _ := by ring
  change (∑ p∈Q.primesLE, (indexWeight p:ℝ)*log p/p)/log Q≤_
  rw [←mul_div_assoc,testMass,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun p hp => term p (Nat.prime_of_mem_primesLE hp)) (log_natCast_nonneg _)

theorem test_mass_diverges : Tendsto (fun Q : ℕ => testMass capacity Q/log Q) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [index_mean_diverges.eventually_ge_atTop (8*b)] with Q h
  linarith only [h,mass_dominates Q]

theorem small_in_polynomial_ranges (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ (X : ℕ) (S : Finset ℕ), S⊆range X → log X≤H*log Q →
      (∀ p∈Q.primesLE,residueCount S p≤capacity p) → (S.card:ℝ)≤ε*Q := by
  filter_upwards [eventually_ge_atTop 2,test_mass_diverges.eventually_ge_atTop (H+2/ε)] with Q two mass
  intro X S inside size cap
  have qpos : (0:ℝ)<log Q := log_pos (by exact_mod_cast (show 1<Q by omega))
  have gap : (2/ε)*log Q≤testMass capacity Q-log X := by
    have lhs := (le_div_iff₀ qpos).mp mass
    nlinarith only [lhs,size]
  by_cases z : S.card=0
  · rw [z,Nat.cast_zero];positivity
  · have pos : (0:ℝ)<S.card := by exact_mod_cast Nat.pos_of_ne_zero z
    have main := larger_inequality S inside capacity (fun p hp => capacity_pos (Nat.prime_of_mem_primesLE hp)) cap
    have first : (S.card:ℝ)*(testMass capacity Q-log X)≤primeLogSum Q := by
      apply (mul_le_mul_iff_right₀ pos).mp
      nlinarith only [main]
    have h := (mul_le_mul_of_nonneg_left gap pos.le).trans (first.trans (primeLogSum_bound Q))
    push_cast at h
    have h2 : (S.card:ℝ)*(2/ε)≤(Q:ℝ)+1 := (mul_le_mul_iff_left₀ qpos).mp (by simpa only [mul_assoc] using h)
    have qq : (1:ℝ)≤Q := by exact_mod_cast (show 1≤Q by omega)
    have hh := (div_le_iff₀ ep).mp (show (S.card:ℝ)*2/ε≤(Q:ℝ)+1 by rwa [mul_div_assoc])
    nlinarith only [hh,mul_le_mul_of_nonneg_right qq ep.le,mul_comm ε (Q:ℝ)]

#print axioms test_mass_diverges
#print axioms small_in_polynomial_ranges
end
end Arxiv.«2211.10788».HosoyaLargerSieve
