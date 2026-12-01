import Green42RealRadialTransform

/-! Fourier multipliers of finite real autocorrelations of translates. -/

open MeasureTheory Finset Green42RealRadialTransform
open scoped FourierTransform ComplexConjugate

namespace Green42TentSplineFourier

noncomputable def spline {ι : Type*} (s : Finset ι) (b loc : ι → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, b i*b j*g (x+(loc i-loc j))

noncomputable def symbol {ι : Type*} (s : Finset ι) (b loc : ι → ℝ) (w : ℝ) : ℂ :=
  ∑ i ∈ s, (b i:ℂ)*phase w (loc i)

theorem shift (g : ℝ → ℝ) (d w : ℝ) :
    𝓕 (complexify (fun x => g (x+d))) w=phase w d * 𝓕 (complexify g) w := by
  rw [transform,transform,← integral_const_mul]
  let H (x : ℝ) := phase w d*(phase w (-x)*(g x:ℂ))
  calc _ = ∫ x : ℝ, H (x+d) := by
             apply integral_congr_ae
             filter_upwards with x
             dsimp [H]
             rw [show -x=d+(-(x+d)) by ring]
             simp only [phase,add_mul,AddChar.map_add_eq_mul,Circle.coe_mul]
             ring
       _ = _ := integral_add_right_eq_self H d

theorem phase_weight_integrable (g : ℝ → ℝ) (h : Integrable g) (w : ℝ) :
    Integrable (fun x => phase w (-x)*(g x:ℂ)) := by
  have c : Continuous (fun x : ℝ => phase w (-x)) := by
    unfold phase
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.neg.mul continuous_const))
  apply h.norm.mono' (c.aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable h.aestronglyMeasurable))
  filter_upwards with x
  simp [phase_norm]

theorem weighted {ι : Type*} (s : Finset ι) (b : ι → ℝ) (g : ι → ℝ → ℝ)
    (hi : ∀ i ∈ s, Integrable (g i)) (w : ℝ) :
    𝓕 (complexify (fun x => ∑ i ∈ s, b i*g i x)) w =
      ∑ i ∈ s, (b i:ℂ)*𝓕 (complexify (g i)) w := by
  simp only [transform]
  calc _ = ∫ x : ℝ, ∑ i ∈ s, (b i:ℂ)*(phase w (-x)*(g i x:ℂ)) := by
             apply integral_congr_ae
             filter_upwards with x
             push_cast
             rw [mul_sum]
             exact sum_congr rfl (fun i _ => by ring)
       _ = _ := by
             rw [integral_finsetSum s (fun i h => (phase_weight_integrable _ (hi i h) w).const_mul _)]
             simp_rw [integral_const_mul]

theorem multiplier {ι : Type*} (s : Finset ι) (b loc : ι → ℝ) (g : ℝ → ℝ)
    (hg : Integrable g) (w : ℝ) :
    𝓕 (complexify (spline s b loc g)) w =
      (‖symbol s b loc w‖^2:ℝ)*𝓕 (complexify g) w := by
  classical
  let F (i j : ι) (x : ℝ) := g (x+(loc i-loc j))
  have hF (i j : ι) : Integrable (F i j) := hg.comp_add_right _
  have val : spline s b loc g = fun x => ∑ i ∈ s, b i*(∑ j ∈ s, b j*F i j x) := by
    ext x
    simp only [spline,F,mul_sum,mul_assoc]
  rw [val,weighted s b _ (fun i _ => integrable_finsetSum _ (fun j _ => (hF i j).const_mul _))]
  simp_rw [weighted s b _ (fun j _ => hF _ j) w]
  simp only [F,shift,phase_sub]
  rw [Complex.ofReal_pow,← Complex.mul_conj',symbol,map_sum]
  simp only [map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end Green42TentSplineFourier
