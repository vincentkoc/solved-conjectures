import CunninghamNormalizedSampleMoments
import CunninghamProductExponentialMoments

/-! Local normalized Cunningham increments and their aggregate variance.
The same normalization serves the product characteristic function and
the uniform bounds for Taylor remainders. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrivateFactors
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

def step (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) {H h x : ℕ} (q : Window H h x) (z : (ZMod (q:ℕ))ˣ) :=
  orbitIncrement a b i q z/scale x

def width (a : ι→ℝ) (x : ℕ) := (2*∑ j,|a j|)/scale x

theorem width_limit (a : ι→ℝ) : Tendsto (width a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop scale_top

theorem width_nonneg (a : ι→ℝ) (x : ℕ) : 0≤width a x := by dsimp [width,scale];positivity

theorem step_bound (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) {H h x : ℕ} (q : Window H h x) (z : (ZMod (q:ℕ))ˣ) :
    |step a b i q z|≤width a x := by
  rw [step,abs_div,abs_of_nonneg (show 0 ≤ scale x from sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (increment_bound _ a z) (sqrt_nonneg _)

theorem simulated_scaled (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x : ℕ) (ω : UnitDraw (Window H h x)) :
    simulated a b i H h x ω/scale x=∑ q,step a b i q (ω q) := by
  rw [simulated_decompose,sum_div]
  rfl

theorem step_centered (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) {H h x : ℕ} (hi : ∀ j,i j∈Icc 1 H)
    (apart : Function.Injective (fun j => (b j,i j))) (q : Window H h x) :
    ∑ z,unitWeight (Window H h x) q z*step a b i q z=0 := by
  simp only [step,←mul_div_assoc,←sum_div]
  change (∑ z,invPhi q*orbitIncrement a b i q z)/_=_
  rw [(orbit_increment_moments a b i hi apart q).1,zero_div]

def stepVariance (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x : ℕ) :=
  ∑ q : Window H h x,moment (unitWeight (Window H h x) q) (step a b i q) 2

theorem step_variance_limit (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H : ℕ) {h : ℕ} (hp : 0<h)
    (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) :
    Tendsto (stepVariance a b i H h) atTop (𝓝 (∑ j,(a j)^2)) := by
  apply (variance_limit a H hp).congr'
  filter_upwards [loglog_top.eventually_ge_atTop 0] with x hx
  unfold stepVariance
  simp only [moment,step,div_pow,←mul_div_assoc,←sum_div,scale,sq_sqrt hx]
  rw [←variance_sum a b i H h x hi apart]
  rfl

#print axioms step_variance_limit
end
end CunninghamChain.OrbitMoments
