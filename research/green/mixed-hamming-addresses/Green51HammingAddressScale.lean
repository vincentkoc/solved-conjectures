import Green51DyadicHammingAddresses
import Green51HammingDeficit

/-! # The exact density-loss constant on a dyadic subsequence -/

open scoped Pointwise

open Filter Real Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical Topology
namespace Green51MixedHamming

theorem exponent_small : Tendsto (fun j : ℕ => (exponent j:ℝ)/(dimension j:ℝ)) atTop (𝓝 0) := by
  have base : Tendsto (fun s : ℕ => (s:ℝ)/(2:ℝ)^s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have grow : Tendsto exponent atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    dsimp [exponent]; omega
  simpa [Function.comp_def,dimension] using base.comp grow

theorem data_ratio : Tendsto (fun j : ℕ => (data_rank j:ℝ)/(dimension j:ℝ)) atTop (𝓝 1) := by
  apply (show Tendsto (fun j : ℕ => 1-(exponent j:ℝ)/(dimension j:ℝ)) atTop (𝓝 1) from
    by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub exponent_small).congr
  intro j
  have eq : (dimension j:ℝ)=data_rank j+exponent j := by exact_mod_cast split j
  have ne : (dimension j:ℝ)≠0 := by unfold dimension; positivity
  field_simp [ne]; linarith only [eq]

theorem data_infinite : Tendsto data_rank atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with j hj
  have rank := rank_eq j
  have aux (j : ℕ) : 3*j+2≤2^(2*j+2) := by
    induction j with
    | zero => decide
    | succ j ih => rw [show 2*(j+1)+2=(2*j+2)+2 by omega,pow_add]; simp; omega
  have h := aux j
  have e := split j
  dsimp [dimension,exponent] at e
  omega

theorem central_scale :
    Tendsto (fun j : ℕ => sqrt (dimension j:ℝ)*Green51HammingCapacity.central (data_rank j))
      atTop (𝓝 (1/sqrt (2*π))) := by
  have first := Green51MiddleMass.central_limit.comp data_infinite
  have ratio := (continuous_sqrt.tendsto (1:ℝ)).comp data_ratio
  have root : Tendsto (fun j => sqrt (data_rank j:ℝ)/sqrt (dimension j:ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sqrt_div (Nat.cast_nonneg _),sqrt_one] using ratio
  have product := first.div root (by norm_num : (1:ℝ)≠0)
  apply (show Tendsto _ _ (𝓝 (1/sqrt (2*π))) from by simpa only [div_one] using product).congr
  intro j
  have mp : (0:ℝ)<data_rank j := by exact_mod_cast (by have := rank_eq j;omega : 0<data_rank j)
  change sqrt (data_rank j:ℝ)*_/(sqrt (data_rank j:ℝ)/sqrt (dimension j:ℝ))=_
  field_simp [(sqrt_pos.mpr mp).ne']

theorem critical_counterexamples :
    ∃ A : (j : ℕ) → Finset (Cube (dimension j)),
      Tendsto (fun j => (dimension j:ℝ)*sqrt (dimension j:ℝ)*(1/2-((A j).dens:ℝ))/(exponent j:ℝ))
        atTop (𝓝 (1/sqrt (2*π))) ∧
      ∀ j (H : Submodule F (Cube (dimension j))), dimension j≤finrank F H+1 →
        ∃ z∈H, 2*dimension j*(representatives (A j) z).card≤2^(dimension j) := by
  choose A size fail using obstruction
  refine ⟨A,central_scale.congr (fun j => ?_),fail⟩
  rw [density_gap (size j)]
  have ep : (exponent j:ℝ)≠0 := by unfold exponent; positivity
  have np : (dimension j:ℝ)≠0 := by unfold dimension; positivity
  field_simp [ep,np]

end Green51MixedHamming

#print axioms Green51MixedHamming.exponent_small
#print axioms Green51MixedHamming.data_ratio
#print axioms Green51MixedHamming.data_infinite
#print axioms Green51MixedHamming.central_scale
#print axioms Green51MixedHamming.critical_counterexamples
