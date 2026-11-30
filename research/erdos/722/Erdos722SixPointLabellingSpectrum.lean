import Erdos722CanonicalRegularProbability
import Erdos722SixPointGroupOrders

/-! A countable spectrum of packing probabilities for the very same six-point designs on powers of sixteen. -/
namespace Erdos722.RegularPoisson
open Finset Filter Topology HigherRegularPacking
open scoped Classical
noncomputable section

abbrev MixedAt (a m : ℕ) := MixedPart a (4*(m+1)-(a+1))

theorem mixedAt_card (a : ℕ) : ∀ᶠ m : ℕ in atTop,Fintype.card (MixedAt a m)=sixOrder m := by
  filter_upwards [eventually_ge_atTop a] with m hm
  rw [mixed_card,sixOrder_dimension,show a+1+(4*(m+1)-(a+1))=4*(m+1) by omega]

theorem reciprocal_six_limit : Tendsto (fun m => 1/(sixOrder m:ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 1).comp sixOrder_grows

theorem cyclic_success_limit :
    Tendsto (fun m => Real.exp (-(involutionDensity (CyclicPart (sixOrder m))*evenBoundary 2))) atTop (𝓝 1) := by
  simpa [Function.comp_def,cyclic_density] using Real.continuous_exp.continuousAt.tendsto.comp
    (reciprocal_six_limit.mul_const (evenBoundary 2)).neg

theorem mixed_success_limit (a : ℕ) :
    Tendsto (fun m => Real.exp (-(involutionDensity (MixedAt a m)*evenBoundary 2))) atTop
      (𝓝 (Real.exp (-(1/(2:ℝ)^(a+1))))) := by
  have lim : Tendsto (fun m => involutionDensity (MixedAt a m)) atTop (𝓝 (2/(2:ℝ)^(a+1))) := by
    have sub := (tendsto_const_nhds (x:=2/(2:ℝ)^(a+1))).sub reciprocal_six_limit
    rw [sub_zero] at sub
    apply sub.congr'
    filter_upwards [mixedAt_card a] with m hm
    rw [mixed_density]
    exact congrArg (fun (n : ℕ) => 2/(2:ℝ)^(a+1)-1/n) hm.symm
  have val : 2/(2:ℝ)^(a+1)*evenBoundary 2=1/(2:ℝ)^(a+1) := by norm_num [evenBoundary]
  simpa only [Function.comp_def,val] using Real.continuous_exp.continuousAt.tendsto.comp
    (lim.mul_const (evenBoundary 2)).neg

theorem same_design_six_point_spectrum (a : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ m : ℕ in atTop,
      (∃ D : Finset (Finset (Fin (sixOrder m))),D.IsBlockDesign 2 6) ∧
      ∀ D : Finset (Finset (Fin (sixOrder m))),D.IsBlockDesign 2 6 →
        |((packingLabellings D (CyclicPart (sixOrder m))).card:ℝ)/(sixOrder m).factorial-1|<ε ∧
        |((packingLabellings D (MixedAt a m)).card:ℝ)/(sixOrder m).factorial-Real.exp (-(1/(2:ℝ)^(a+1)))|<ε := by
  have half : 0<ε/2 := half_pos ep
  have law := sixOrder_grows.eventually (canonical_regular_probability (r:=2) (by decide) half)
  filter_upwards [sixOrder_designs,mixedAt_card a,law,Metric.tendsto_nhds.mp cyclic_success_limit _ half,
    Metric.tendsto_nhds.mp (mixed_success_limit a) _ half] with m des order approx cyc mix
  refine ⟨des,?_⟩
  intro D hd
  have c := approx D hd (CyclicPart (sixOrder m)) (cyclic_card _)
  have b := approx D hd (MixedAt a m) order
  rw [Real.dist_eq] at cyc mix
  constructor
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add c cyc).trans_eq (add_halves ε))
  · exact (abs_sub_le _ _ _).trans_lt ((add_lt_add b mix).trans_eq (add_halves ε))

theorem universal_success_lower {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r+2) →
      ∀ (G : Type*) [Group G] [Fintype G],Fintype.card G=v →
        Real.exp (-(evenBoundary r))-ε<((packingLabellings D G).card:ℝ)/v.factorial := by
  filter_upwards [canonical_regular_probability rank ep] with v h
  intro D hd G _ _ order
  have close := (abs_lt.mp (h D hd G order)).1
  have bp : 0≤evenBoundary r := by unfold evenBoundary;positivity
  have cp := mul_le_of_le_one_left bp (involutionDensity_le_one (G:=G))
  have mono := Real.exp_le_exp.mpr (neg_le_neg cp)
  linarith only [close,mono]

#print axioms mixedAt_card
#print axioms reciprocal_six_limit
#print axioms cyclic_success_limit
#print axioms mixed_success_limit
#print axioms same_design_six_point_spectrum
#print axioms universal_success_lower
end
end Erdos722.RegularPoisson
