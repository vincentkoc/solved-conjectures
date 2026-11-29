import ThetaOddMeshIntegral
import Mathlib.MeasureTheory.Function.Floor

/-! Dominated convergence of odd midpoint sums with integrable power bounds at both ends. -/
namespace Arxiv.«2501.03234».ThetaImproperMidpoints
open Filter Real Set MeasureTheory ThetaOddMeshIntegral
open scoped Topology
noncomputable section

def envelope (A x : ℝ) := if x≤2 then A*(x/2)^(-(1/2:ℝ)) else A*(x/2)^(-(3/2:ℝ))

theorem integrable (A : ℝ) : IntegrableOn (envelope A) (Ioi 0) := by
  have hs : IntegrableOn (fun x : ℝ => x^(-(1/2:ℝ))) (Ioc 0 2) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<2)]
    norm_num
  have ht := integrableOn_Ioi_rpow_of_lt (show -(3/2:ℝ)< -1 by norm_num) (show (0:ℝ)<2 by norm_num)
  have h₁ : IntegrableOn (envelope A) (Ioc 0 2) := by
    apply IntegrableOn.congr_fun (hs.const_mul (A/2^(-(1/2:ℝ)))) _ measurableSet_Ioc
    intro x hx
    rw [envelope,if_pos hx.2,div_rpow hx.1.le (by norm_num)]
    ring
  have h₂ : IntegrableOn (envelope A) (Ioi 2) := by
    apply IntegrableOn.congr_fun (ht.const_mul (A/2^(-(3/2:ℝ)))) _ measurableSet_Ioi
    intro x hx
    rw [envelope,if_neg (not_le.mpr hx),div_rpow (by linarith only [mem_Ioi.mp hx]) (by norm_num)]
    ring
  have hset : Ioc (0:ℝ) 2 ∪ Ioi 2=Ioi 0 := by ext x;simp only [mem_union,mem_Ioc,mem_Ioi];grind
  rw [←hset];exact h₁.union h₂

theorem major {f : ℝ → ℝ} {A : ℝ} (hA : 0≤A)
    (H : ∀ (p k : ℕ),0<p → let y := (2*(k:ℝ)+1)/p
      |f y|≤A*y^(-(1/2:ℝ)) ∧ (1≤y → |f y|≤A*y^(-(3/2:ℝ))))
    {p : ℕ} (hp : 0<p) {x : ℝ} (hx : 0<x) : |f (point p x)|≤envelope A x := by
  have hg := (geometry hp hx.le).1
  have hh := H p (index p x) hp
  by_cases h : x≤2
  · rw [envelope,if_pos h]
    exact hh.1.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hg (by norm_num)) hA)
  · rw [envelope,if_neg h]
    exact (hh.2 (le_trans (by linarith : 1≤x/2) hg)).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hg (by norm_num)) hA)

theorem integrable_limit {f : ℝ → ℝ} {A : ℝ} (hA : 0≤A)
    (hf : ∀ x : ℝ,0<x → ContinuousAt f x)
    (H : ∀ (p k : ℕ),0<p → let y := (2*(k:ℝ)+1)/p
      |f y|≤A*y^(-(1/2:ℝ)) ∧ (1≤y → |f y|≤A*y^(-(3/2:ℝ)))) : IntegrableOn f (Ioi 0) := by
  have hc : ContinuousOn f (Ioi 0) := fun x hx => (hf x hx).continuousWithinAt
  apply (integrable A).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (((hf x hx).tendsto.comp (converges (le_of_lt hx))).abs)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp;exact major hA H hp hx

theorem original {f : ℝ → ℝ} {A : ℝ} (hA : 0≤A)
    (hf : ∀ x : ℝ,0<x → ContinuousAt f x)
    (H : ∀ (p k : ℕ),0<p → let y := (2*(k:ℝ)+1)/p
      |f y|≤A*y^(-(1/2:ℝ)) ∧ (1≤y → |f y|≤A*y^(-(3/2:ℝ)))) :
    Tendsto (fun p : ℕ => ∑' k : ℕ,2/(p:ℝ)*f ((2*(k:ℝ)+1)/p)) atTop (𝓝 (∫ x in Ici 0,f x)) := by
  let Fn := fun (p : ℕ) (x : ℝ) => f (point p x)
  have hmeas (p : ℕ) : Measurable (Fn p) := by
    apply (measurable_of_countable (fun k : ℕ => f ((2*(k:ℝ)+1)/p))).comp
    unfold index;apply Measurable.nat_floor;fun_prop
  have hbound (p : ℕ) (hp : 0<p) : ∀ᵐ x ∂volume.restrict (Ioi 0),‖Fn p x‖≤envelope A x := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simpa only [Fn,Real.norm_eq_abs] using (major hA H hp (show 0<x from hx))
  have hh : Tendsto (fun p => ∫ x in Ioi 0,Fn p x) atTop (𝓝 (∫ x in Ioi 0,f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (envelope A)
    · exact Eventually.of_forall (fun p => (hmeas p).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp;exact hbound p hp
    · exact integrable A
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact (hf x hx).tendsto.comp (converges (le_of_lt hx))
  rw [integral_Ici_eq_integral_Ioi]
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  have hI : IntegrableOn (Fn p) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrable A).mono' (hmeas p).aestronglyMeasurable (hbound p hp)
  have he := (ThetaOddMeshIntegral.integral hp f hI).tsum_eq
  rw [integral_Ici_eq_integral_Ioi] at he
  exact he.symm

#print axioms original
end
end Arxiv.«2501.03234».ThetaImproperMidpoints
