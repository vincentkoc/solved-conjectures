import Green53RandomBasisRelations
import Green53MedianDualHoleCounts

/-! # Uniform median profiles and erasure budgets for almost every tuple of bases -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings Green53BasisHoles Green53DirectionalPairs
open scoped Classical Pointwise

noncomputable def profile_failures (K n:ℕ) (ε:ℝ) : Finset (Fin K→Frame n) :=
  univ.filter fun b=>∃ c y,ε≤|medianFraction b c y-∏ i,directionFactor (flippedRate b y i)|

theorem rare_profile (K:ℕ) {ε:ℝ} (ep:0<ε) : ∀ᶠ n in atTop,
    (profile_failures K n ε).card*2^(n/4-1)≤Fintype.card (Fin K→Frame n) := by
  obtain ⟨d,N,h⟩ := profile_test (Fin K) ep
  have result := exceptional_test K (fun _ b=>∀ c y,|medianFraction b c y-∏ i,directionFactor (flippedRate b y i)|<ε) d N h
  simpa [profile_failures,not_forall,not_lt] using result

noncomputable def hole_failures (K n:ℕ) (ε η:ℝ) : Finset (Fin K→Frame n) :=
  univ.filter fun b=>∃ c T,(T.card:ℝ)/(2:ℝ)^n≤η ∧ K*Real.exp (ε*n)<((missingDirections b c T).card:ℝ)

theorem rare_holes (K:ℕ) {ε:ℝ} (ep:0<ε) : ∃ η:ℝ,0<η ∧ ∀ᶠ n in atTop,
    (hole_failures K n ε η).card*2^(n/4-1)≤Fintype.card (Fin K→Frame n) := by
  obtain ⟨η,hη,d,N,h⟩ := hole_test (Fin K) ep
  refine ⟨η,hη,?_⟩
  have result := exceptional_test K (fun n b=>∀ c T,(T.card:ℝ)/(2:ℝ)^n≤η →
      ((missingDirections b c T).card:ℝ)≤(K:ℝ)*Real.exp (ε*n)) d N (by simpa using h)
  simpa [hole_failures,not_forall,not_le] using result

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.profile_failures
#print axioms Green53DualDistancePairs.rare_profile
#print axioms Green53DualDistancePairs.hole_failures
#print axioms Green53DualDistancePairs.rare_holes
