import Green33PolynomialReflection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Reflection stability up to unordered-pair excess o(k^(6/5)). -/
namespace Green33PolynomialReflection
open Finset Filter Green33ReflectionRigidity Green33TranslateOverlap
open scoped Pointwise Topology

theorem power_cost {k E : ℕ→ℝ} (kp : ∀ i,0≤k i) (ep : ∀ i,0≤E i)
    (grow : Tendsto k atTop atTop)
    (cost : Tendsto (fun i => E i/(k i)^((6:ℝ)/5)) atTop (𝓝 0)) :
    Tendsto (fun i => (E i+1)^((5:ℝ)/6)/k i) atTop (𝓝 0) := by
  have g := (tendsto_rpow_atTop (by norm_num : 0<(6:ℝ)/5)).comp grow
  have tiny : Tendsto (fun i => E i/(k i)^((6:ℝ)/5)+1/(k i)^((6:ℝ)/5)) atTop (𝓝 0) := by
    simpa only [add_zero,Function.comp_apply] using cost.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop g)
  apply (tiny.rpow_const_nhds_zero (by norm_num : 0<(5:ℝ)/6)).congr
  intro i
  change (E i/(k i)^((6:ℝ)/5)+1/(k i)^((6:ℝ)/5))^((5:ℝ)/6)=_
  rw [←add_div,Real.div_rpow (by linarith [ep i]) (Real.rpow_nonneg (kp i) _),
    ←Real.rpow_mul (kp i)]
  norm_num

variable {N : ℕ→ℕ+}

/-- Excess of order o(k^(6/5)) forces one reflection to contain all but a
vanishing fraction of labels, without a restriction on the number of pieces. -/
theorem relative_reflection (A : ∀ i,Finset (ZMod (N i)))
    (grow : Tendsto (fun i => ((A i).card:ℝ)) atTop atTop)
    (holes : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((A i).card:ℝ)^2) atTop (𝓝 0))
    (cost : Tendsto (fun i => (sumExcess (A i):ℝ)/((A i).card:ℝ)^((6:ℝ)/5)) atTop (𝓝 0)) :
    ∃ s : ∀ i,ZMod (N i),
      Tendsto (fun i => (((A i)\reflectedPart (A i) (s i)).card:ℝ)/(A i).card) atTop (𝓝 0) := by
  let k i := ((A i).card:ℝ)
  let h i := ((univ\(A i+A i)).card:ℝ)
  let e i := (sumExcess (A i):ℝ)
  have W (i) : ∃ s : ZMod (N i), (((A i)\reflectedPart (A i) s).card:ℝ)≤
      3+2*h i/k i+5*(e i+1)^((5:ℝ)/6) := by
    rcases (A i).eq_empty_or_nonempty with empty|ne
    · refine ⟨0,?_⟩
      rw [empty,empty_sdiff,card_empty,Nat.cast_zero]
      dsimp only [h,k,e];positivity
    · exact polynomial_reflection (A i) ne
  choose s b using W
  refine ⟨s,?_⟩
  have rate := power_cost (k:=k) (E:=e) (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _) grow cost
  have major := (((tendsto_const_nhds (x:=(3:ℝ))).div_atTop grow).add (holes.const_mul 2)).add (rate.const_mul 5)
  norm_num at major
  apply squeeze_zero (fun i => by positivity) _ major
  intro i
  have z := div_le_div_of_nonneg_right (b i) (show 0≤k i from Nat.cast_nonneg _)
  simpa only [add_div,div_div,←pow_two,mul_div_assoc,h,k,e] using z

#print axioms power_cost
#print axioms relative_reflection
end Green33PolynomialReflection
