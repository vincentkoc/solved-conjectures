import Green51MixedFlatTuples
import Green51MixedGraphLayers
import Green51ReducedQueryDimensions

/-! # The two graph moments for independent negative and positive tuples -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Module Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

abbrev Chart (n r k h : ℕ) := Sample (Cube n × Cube r) k h

theorem chart_population (n r k h : ℕ) : (Fintype.card (Chart n r k h):ℝ)=population n r k h := by
  change (Fintype.card (Trial n r k × Trial n r h):ℝ)=_
  rw [Fintype.card_prod,Nat.cast_mul,sample_count,sample_count,population]

theorem chart_first (n r k h : ℕ) : (∑ a : Chart n r k h,((yes graph a).card:ℝ))=
    population n r k h*(family n r*weight r k h) := by
  have c := congrArg (Nat.cast : ℕ → ℝ) (mixed_first k h (graph (n:=n) (r:=r)))
  push_cast at c
  rw [c]
  simp_rw [trial_density]
  simp only [sum_const,card_univ,nsmul_eq_mul,map_count,Nat.cast_pow,Nat.cast_ofNat,family]
  ring

theorem chart_second (n k h : ℕ) {r : ℕ} (hr : 0< r) :
    (∑ a : Chart n r k h,((yes graph a).card:ℝ)^2)=
    population n r k h*(weight r k h)^2*family n r*mixedRanks n r k h := by
  have c := congrArg (Nat.cast : ℕ → ℝ) (mixed_second k h (graph (n:=n) (r:=r)))
  push_cast at c
  rw [c]
  let val (m : Hom n r) := (ratio r (r-finrank (ZMod 2) m.range))^k * (2:ℝ)^((r-finrank (ZMod 2) m.range)*h)
  have sums (f : Hom n r) : (∑ g : Hom n r,val (f-g))=mixedRanks n r k h :=
    (Equiv.subLeft f).sum_comp val
  simp_rw [pair_density hr]
  change (∑ f : Hom n r,∑ g : Hom n r, population n r k h*(weight r k h)^2*val (f-g))=_
  simp_rw [←mul_sum,sums]
  simp only [sum_const,card_univ,nsmul_eq_mul,map_count,Nat.cast_pow,Nat.cast_ofNat,family]
  ring

theorem reduced_mean (b r k h : ℕ) : family (b+h) r*weight r k h=graphMean b r k := by
  unfold family weight inside graphMean
  rw [Nat.mul_add,pow_add,div_pow,one_pow,←pow_mul]
  field_simp
  <;> ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.chart_population
#print axioms Green51HiddenQuotientExperiments.chart_first
#print axioms Green51HiddenQuotientExperiments.chart_second
#print axioms Green51HiddenQuotientExperiments.reduced_mean
