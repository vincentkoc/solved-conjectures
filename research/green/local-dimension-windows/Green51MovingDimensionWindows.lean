import Green51LocalDimensionCounts

/-! # A uniform proportion estimate for moving dimension intervals -/

open scoped Pointwise

open Filter Green51CircuitQuantization
open scoped Topology
namespace Green51CorrectionDistribution

def widthFactor (T : ℕ) := 2*radius T+1

theorem local_fraction {X W T : ℕ} (large : 2*radius T≤ X) (wp : 0< W) :
    ((localRare X W T).card:ℝ)/W≤ (widthFactor T:ℝ)/W+
      8*((widthFactor T:ℝ)*2^T/(X:ℝ)^2)*(1+(widthFactor T:ℝ)/W) := by
  have xp : 0< X := by dsimp [radius] at large;omega
  have x : (0:ℝ)< X := by exact_mod_cast xp
  have w : (0:ℝ)< W := by exact_mod_cast wp
  have v := local_count (W:=W) large
  have step : (X:ℝ)^2*(localRare X W T).card≤
      (widthFactor T:ℝ)*((X:ℝ)^2+8*2^T*((W:ℝ)+widthFactor T)) := by
    have q : W+2*radius T+1=W+widthFactor T := by dsimp [widthFactor];omega
    rw [q] at v
    exact_mod_cast v
  field_simp
  nlinarith only [step]

theorem moving_windows {X W T : ℕ → ℕ}
    (large : ∀ᶠ i : ℕ in atTop, 2*radius (T i)≤ X i)
    (nonempty : ∀ᶠ i : ℕ in atTop, 0< W i)
    (width : Tendsto (fun i => (widthFactor (T i):ℝ)/W i) atTop (𝓝 0))
    (spacing : Tendsto (fun i => (widthFactor (T i):ℝ)*2^(T i)/(X i:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => ((localRare (X i) (W i) (T i)).card:ℝ)/W i) atTop (𝓝 0) := by
  have z := width.add ((spacing.const_mul 8).mul ((tendsto_const_nhds (x:=(1:ℝ))).add width))
  simp only [mul_zero,add_zero,zero_mul,Pi.add_apply,Pi.mul_apply] at z
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ z
  filter_upwards [large,nonempty] with i hi hn
  exact local_fraction hi hn

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.widthFactor
#print axioms Green51CorrectionDistribution.local_fraction
#print axioms Green51CorrectionDistribution.moving_windows
