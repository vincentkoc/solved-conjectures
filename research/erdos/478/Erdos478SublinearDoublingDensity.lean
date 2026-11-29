import Erdos478TwoExceptionalPrimeSets
import Erdos478SmallDoublingSurvival

/-! For every fixed doubling constant and every sublinear power size, the
collision deficit survives arbitrary carrier deletions at relative density one. -/
namespace Erdos478.DoublingErasures
open Finset Filter Topology Real ProgressionErasures PrimeSpacing GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

theorem coefficient_root_eventually_fits (s : ℕ) {δ : ℝ} (dp : 0<δ) :
    ∀ᶠ p : ℕ in atTop,coefficientRoot s p^s≤CriticalErasures.width δ p := by
  filter_upwards [(coefficient_volume_limit s).eventually_lt_const dp,eventually_gt_atTop 1] with p below big
  have pos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have logpos : 0<log p := log_pos (by exact_mod_cast big)
  apply Nat.le_floor
  rw [Nat.cast_pow,le_div_iff₀ logpos]
  exact ((div_lt_iff₀ pos).mp below).le

theorem fixed_carrier_density (pit : DegreeOnePrimeIdealTheorem) (K m b D : ℕ) :
    Tendsto (fun X => primeFraction X (Survival K m b D)) atTop (𝓝 1) := by
  let s := capacity K m
  let A := countingAverage pit
  apply dense_of_two_exceptions pit
  intro ε ep
  obtain ⟨T,sz,bands,rare⟩ := frequent_bands A (2*(D+s*b)) 0 ep
  let F := AffineEndpointSets.obstruction s (bandCap T)
  have sp : 0<s := by dsimp [s,capacity];positivity
  obtain ⟨δ,dp,_,thin⟩ := AffineEndpointSets.obstruction_quantile sp
    (AffineEndpointSets.obstruction_regular s (bandCap T)) ep
  refine ⟨fun p => ¬Active T p,AffineEndpointSets.criticalEvent F δ,?_,?_,thin⟩
  · filter_upwards [survival_of_active_bands T bands (K:=K) (m:=m) (b:=b) (D:=D) sz.ge,
      coefficient_root_eventually_fits s dp] with p good fits pr failed
    by_contra! both
    exact failed (good pr both.1 (fun obstruction => both.2 ⟨_,fits,obstruction⟩))
  · filter_upwards [rare] with X small
    change A.avg X (primeEvent (fun p => ¬Active T p))<ε at small
    have eq (P : ℕ → Prop) : A.avg X (primeEvent P)=primeFraction X P := ordinary_event X P
    rwa [eq] at small

#print axioms coefficient_root_eventually_fits
#print axioms fixed_carrier_density
end
end Erdos478.DoublingErasures
