import ArtinFixedTruncationLimit
import ArtinUniformExceptionFraction

/-! Normalization of the prime-progression error by the number of primes. -/

set_option pp.fullNames true

open Filter Finset Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem level_of_log_bound {C : ℝ} (pos : 0 ≤ C)
    (bv : ∀ᶠ X : ℕ in atTop, (∑ d ∈ Icc 1 (cutoff X), error X d) ≤
      C*X/(Real.log X)^2) : Level := by
  have topo := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have vanish : Tendsto (fun X : ℕ => (4*C)/Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop topo
  unfold Level
  refine squeeze_zero' (Eventually.of_forall (fun X => div_nonneg (sum_nonneg
    (fun d _ => abs_nonneg _)) (by positivity))) ?_ vanish
  filter_upwards [bv,prime_lower,Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)]
    with X hsum hlow hpi
  have lg : 0 < Real.log X := by linarith [hlow.1]
  have pp : 0 < (X.primeCounting:ℝ) := by exact_mod_cast (show 0 < X.primeCounting from hpi)
  apply (div_le_iff₀ pp).mpr
  apply hsum.trans
  apply (div_le_iff₀ (sq_pos_of_pos lg)).mpr
  have num := mul_le_mul_of_nonneg_left hlow.2 pos
  calc
    _ ≤ C*(4*X.primeCounting*Real.log X) := num
    _ = _ := by field_simp

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.level_of_log_bound

end ArtinPrimitiveRootsConjecture.TranslatedVariance
