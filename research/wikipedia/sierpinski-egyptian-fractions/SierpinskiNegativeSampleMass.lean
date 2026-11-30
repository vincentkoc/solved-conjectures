import CunninghamPrivateFactorScales
import FeitThompsonProgressionMertens

/-! # Reciprocal mass of the residue-three primes in the eighth-root sample -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset Real Filter CunninghamChain.PrivateFactors
open FeitThompsonPrimeConjecture.PrimeRows (discounted progression_mertens_lower)
open scoped Topology
noncomputable section

def negativeSample (y : ℕ) : Finset ℕ :=
  (range (y+1)).filter fun q ↦ q.Prime ∧ q%4=3

theorem negative_mass (y : ℕ) :
    discounted {n : ℕ | (n:ZMod 4)=3} y 0 ≤ mass (negativeSample y) := by
  classical
  unfold discounted mass negativeSample
  rw [sum_filter]
  apply sum_le_sum
  intro q _
  have cl : (q:ZMod 4)=3 ↔ q%4=3 := ZMod.natCast_eq_natCast_iff' q 3 4
  by_cases h : q.Prime ∧ q%4=3
  · have rat : 1/(q:ℝ) ≤ 1/(q.totient:ℝ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast Nat.totient_pos.mpr h.1.pos
      · exact_mod_cast Nat.totient_le q
    simpa [Set.mem_ofPred_eq,cl,h.1,h.2,rpow_neg (Nat.cast_nonneg q),one_div] using rat
  · simp [cl,h]

theorem negative_moving_mass :
    ∀ᶠ X : ℕ in atTop, loglogN X/4 ≤ mass (negativeSample (sampleCut X)) := by
  obtain ⟨D,_,bound⟩ := progression_mertens_lower (m:=4) (3:ZMod 4) (by decide +kernel)
  have top : Tendsto sampleCut atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)
  have logs := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp top)
  have grow := loglog_top.eventually_ge_atTop (4*D-2*log (1/16:ℝ))
  filter_upwards [logs.eventually_ge_atTop 1,grow,eventually_ge_atTop 65536] with X one high big
  have xp : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have Ylo : (X:ℝ)^(1/8:ℝ)/2 ≤ sampleCut X := by
    have fy := Nat.lt_floor_add_one ((X:ℝ)^(1/8:ℝ))
    have two : (2:ℝ) ≤ (X:ℝ)^(1/8:ℝ) := by
      rw [←Real.rpow_le_rpow_iff (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg (by positivity) _) (by norm_num : (0:ℝ)<8)]
      rw [←Real.rpow_mul (by positivity),show (1/8:ℝ)*8=1 by norm_num,Real.rpow_one]
      norm_num at *
      linarith
    dsimp [sampleCut];linarith
  have xlog : 16*log 2 ≤ log X := by
    calc
      _ = log (65536:ℝ) := by rw [show (65536:ℝ)=2^(16:ℕ) by norm_num,log_pow];norm_num
      _ ≤ _ := log_le_log (by norm_num) (by exact_mod_cast big)
  have yl := log_le_log (by positivity : (0:ℝ)<(X:ℝ)^(1/8:ℝ)/2) Ylo
  rw [log_div (Real.rpow_pos_of_pos (by positivity) _).ne' (by norm_num),log_rpow (by positivity)] at yl
  have half : (1/16:ℝ)*log X ≤ log (sampleCut X) := by linarith
  have ll := log_le_log (mul_pos (by norm_num) (log_pos (by exact_mod_cast (show 1<X by omega)))) half
  rw [log_mul (by norm_num) (log_pos (by exact_mod_cast (show 1<X by omega))).ne'] at ll
  have lower := (bound _ one).trans (negative_mass _)
  norm_num [show (4:ℕ).totient=2 by decide] at lower
  change 4*D-2*log (1/16:ℝ) ≤ log (log X) at high
  dsimp [loglogN]
  linarith

end
end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.negative_mass
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.negative_moving_mass
