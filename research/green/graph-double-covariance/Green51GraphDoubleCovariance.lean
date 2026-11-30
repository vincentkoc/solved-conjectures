import Green51GraphDensityVariance
import Green51AspectVarianceLaw

/-! # The variance of a uniformly sampled binary graph sumset -/

open scoped Pointwise

open Filter Finset Green53BasisHoles
open scoped Topology Classical Pointwise
namespace Green51GraphDoubleCovariance
local notation "F" => ZMod 2

theorem binary_limit {x y : ℕ→ℕ} (E : ∀ i : ℕ, Cube (x i+y i) ≃+ Cube (x i)×Cube (y i))
    {c : ℝ} (hc : 0<c) (gx : Tendsto x atTop atTop) (gy : Tendsto y atTop atTop)
    (ratio : Tendsto (fun i => (2:ℝ)^(x i)/(2:ℝ)^(y i)) atTop (𝓝 c)) :
    Tendsto (fun i => ((2:ℝ)^(y i))^2*density_variance (E i)) atTop (𝓝 (variance_constant c)) := by
  let r := fun i => 2^(x i)/4
  have pow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have cut : ∀ᶠ i : ℕ in atTop, (2:ℕ)^(x i)=4*r i := by
    filter_upwards [gx.eventually_ge_atTop 2] with i h
    dsimp [r]
    have eq : (2:ℕ)^(x i)=4*2^(x i-2) := by
      conv_lhs => rw [show x i=2+(x i-2) by omega,pow_add]
      rfl
    rw [eq];omega
  have shape : ∀ᶠ i : ℕ in atTop, (2:ℝ)^(x i)=4*(r i:ℝ) := cut.mono fun i hi => by exact_mod_cast hi
  have h := aspect_limit hc (pow.comp gx) (pow.comp gy) shape ratio
  apply h.congr'
  filter_upwards [cut,gy.eventually_ge_atTop 1] with i split yp
  have card (j : ℕ) : Fintype.card (Cube j)=2^j := by simp [Cube,Fintype.card_pi]
  have qq : 2≤Fintype.card (Cube (y i)) := (card _).symm ▸ (Nat.pow_le_pow_right (by decide : 0<2) yp)
  have v := graph_covariance (E i) (r i) ((card _).trans split) qq
  simpa only [card,Nat.cast_pow,Nat.cast_ofNat,Function.comp_apply] using v.symm

theorem fixed_aspect (a b : ℕ) (E : ∀ m : ℕ, Cube ((m+a)+(m+b)) ≃+ Cube (m+a)×Cube (m+b)) :
    Tendsto (fun m => ((2:ℝ)^(m+b))^2*density_variance (E m)) atTop
      (𝓝 (variance_constant ((2:ℝ)^a/2^b))) := by
  apply binary_limit E (by positivity)
    (by apply tendsto_atTop.mpr;intro k;filter_upwards [eventually_ge_atTop k] with n h;omega)
    (by apply tendsto_atTop.mpr;intro k;filter_upwards [eventually_ge_atTop k] with n h;omega)
  apply tendsto_const_nhds.congr'
  filter_upwards with m
  simp only [pow_add]
  field_simp

theorem balanced_constant : variance_constant 1=Real.exp (-(1/2:ℝ))-(5/4:ℝ)*(Real.exp (-(1/2:ℝ)))^2 := by
  unfold variance_constant
  ring

theorem odd_constant : variance_constant 2=(Real.exp (-1)-(Real.exp (-1))^2)/2 := by
  unfold variance_constant
  norm_num
  <;> ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.binary_limit
#print axioms Green51GraphDoubleCovariance.fixed_aspect
#print axioms Green51GraphDoubleCovariance.balanced_constant
#print axioms Green51GraphDoubleCovariance.odd_constant
