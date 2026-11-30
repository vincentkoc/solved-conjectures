import Green51RandomGraphMomentLimits
import Green51CrowdedGraphFlatRates
import Green51SparseFlatAsymptotic

/-! # Typical double densities for binary function graphs -/

open scoped Pointwise

open Finset Filter Green53BasisHoles Green51SparseFlatMatchings
open scoped Classical Topology Pointwise
namespace Green51TypicalGraphDoubles
local notation "F" => ZMod 2

noncomputable def chart (n u v : ℕ) (h : n=u+v) : Cube n ≃+ Cube u×Cube v :=
  (LinearEquiv.ofFinrankEq (R:=F) (Cube n) (Cube u×Cube v) (by simp [Cube,Module.finrank_prod,h])).toAddEquiv

noncomputable def fraction {X Y : Type*} [Fintype X] [Fintype Y] (B : Finset (X → Y)) : ℝ :=
  (B.card:ℝ)/(Fintype.card Y:ℝ)^Fintype.card X

theorem fraction_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (B : Finset (X → Y)) : 0≤fraction B := by
  unfold fraction;positivity

theorem fraction_mono {X Y : Type*} [Fintype X] [Fintype Y] {B C : Finset (X → Y)} (h : B⊆C) :
    fraction B≤fraction C := by unfold fraction;gcongr

theorem distant_bound {n u v : ℕ} (E : Cube n ≃+ Cube u×Cube v) (big : 1≤v)
    {z ε : ℝ} (he : 0<ε) (near : |mean_density (2^u) (2^v)-z|≤ε/2) :
    fraction (distant E.toEquiv z ε) ≤ 4/((2:ℝ)^v*ε^2) := by
  classical
  have c (i : ℕ) : Fintype.card (Cube i)=2^i := by simp [Cube,Fintype.card_pi]
  have hq : 2 ≤ Fintype.card (Cube v) := by rw [c];exact Nat.pow_le_pow_right (by decide : 0<2) big
  let a := mean_density (2^u) (2^v)
  let B := distant E.toEquiv a (ε/2)
  have sub : distant E.toEquiv z ε ⊆ B := by
    intro f hf
    simp only [distant,B,mem_filter,mem_univ,true_and] at hf ⊢
    have tr := abs_sub_le (density E.toEquiv f) a z
    change |a-z|≤ε/2 at near
    linarith
  have hb := density_tail E hq (show 0≤ε/2 by linarith)
  simp only [c,Nat.cast_pow,Nat.cast_ofNat] at hb
  have hv : (2:ℝ)^v*(ε/2)^2*(B.card:ℝ) ≤ ((2:ℝ)^v)^(2^u) := hb
  refine (fraction_mono sub).trans ?_
  unfold fraction
  simp only [c,Nat.cast_pow,Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hv]

theorem typical_limit (n u v : ℕ → ℕ) (E : ∀ m, Cube (n m) ≃+ Cube (u m)×Cube (v m))
    {z : ℝ} (hv : Tendsto v atTop atTop)
    (hm : Tendsto (fun m => mean_density (2^(u m)) (2^(v m))) atTop (𝓝 z)) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (distant (E m).toEquiv z ε)) atTop (𝓝 0) := by
  have iq : Tendsto (fun m => ((2:ℝ)^(v m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℝ))).comp hv)
  have upper : Tendsto (fun m => 4/((2:ℝ)^(v m)*ε^2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm] using iq.const_mul (4*(ε^2)⁻¹)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun m => fraction_nonneg _
  · filter_upwards [hv.eventually_ge_atTop 1,(Metric.tendsto_nhds.mp hm) (ε/2) (by linarith)] with m vm close
    exact distant_bound _ vm he (by simpa [Real.dist_eq] using close.le)

theorem square_density (E : ∀ m : ℕ, Cube (2*m) ≃+ Cube m×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (distant (E m).toEquiv (1-Real.exp (-(1/2:ℝ))) ε)) atTop (𝓝 0) :=
  typical_limit _ _ _ E tendsto_id balanced_limit he

theorem odd_density (E : ∀ m : ℕ, Cube (2*m+1) ≃+ Cube (m+1)×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (distant (E m).toEquiv (1-Real.exp (-1)) ε)) atTop (𝓝 0) :=
  typical_limit _ _ _ E tendsto_id rectangular_limit he

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.chart
#print axioms Green51TypicalGraphDoubles.fraction
#print axioms Green51TypicalGraphDoubles.fraction_nonneg
#print axioms Green51TypicalGraphDoubles.fraction_mono
#print axioms Green51TypicalGraphDoubles.distant_bound
#print axioms Green51TypicalGraphDoubles.typical_limit
#print axioms Green51TypicalGraphDoubles.square_density
#print axioms Green51TypicalGraphDoubles.odd_density
