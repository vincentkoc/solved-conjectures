import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Information in a finite experiment with arbitrary real probabilities -/
namespace Erdos478.WeightedInformation
open Finset Real
noncomputable section
variable {X Y : Type*}

/-- A finite probability law on its positive support. Values of weight outside this support are unused. -/
structure Law (X : Type*) where
  support : Finset X
  weight : X → ℝ
  positive : ∀ x∈support,0<weight x
  total : ∑ x∈support,weight x=1

namespace Law
variable (P : Law X)

def mean (g : X → ℝ) : ℝ := ∑ x∈P.support,P.weight x*g x

def mass [DecidableEq Y] (f : X → Y) (y : Y) : ℝ :=
  ∑ x∈P.support.filter (fun x => f x=y),P.weight x

def info [DecidableEq Y] (f : X → Y) (x : X) : ℝ := -log (P.mass f (f x))

def entropy [DecidableEq Y] (f : X → Y) : ℝ := P.mean (P.info f)

def sourceEntropy : ℝ := P.mean fun x => -log (P.weight x)

theorem mass_ge [DecidableEq Y] (f : X → Y) {x : X} (hx : x∈P.support) :
    P.weight x≤P.mass f (f x) := by
  apply single_le_sum (fun a ha => (P.positive a (mem_filter.mp ha).1).le)
  exact mem_filter.mpr ⟨hx,rfl⟩

theorem mass_le_one [DecidableEq Y] (f : X → Y) (y : Y) : P.mass f y≤1 := by
  rw [←P.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun a ha _ => (P.positive a ha).le

theorem mass_total [DecidableEq Y] (f : X → Y) :
    ∑ y∈P.support.image f,P.mass f y=1 := by
  rw [←P.total]
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) P.weight

theorem info_nonneg [DecidableEq Y] (f : X → Y) {x : X} (hx : x∈P.support) : 0≤P.info f x :=
  neg_nonneg.mpr (log_nonpos ((P.positive x hx).trans_le (P.mass_ge f hx)).le (P.mass_le_one f _))

theorem entropy_nonneg [DecidableEq Y] (f : X → Y) : 0≤P.entropy f :=
  sum_nonneg fun x hx => mul_nonneg (P.positive x hx).le (P.info_nonneg f hx)

theorem entropy_le_source [DecidableEq Y] (f : X → Y) : P.entropy f≤P.sourceEntropy := by
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (neg_le_neg (log_le_log (P.positive x hx) (P.mass_ge f hx))) (P.positive x hx).le

theorem source_nonneg : 0≤P.sourceEntropy :=
  (P.entropy_nonneg (fun _ => ())).trans (P.entropy_le_source (fun _ => ()))

theorem mean_mono {f g : X → ℝ} (h : ∀ x∈P.support,f x≤g x) : P.mean f≤P.mean g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.positive x hx).le

@[simp] theorem mean_const (c : ℝ) : P.mean (fun _ => c)=c := by simp [mean,←sum_mul,P.total]
theorem mean_add (f g : X → ℝ) : P.mean (fun x => f x+g x)=P.mean f+P.mean g := by
  simp [mean,mul_add,sum_add_distrib]
theorem mean_smul (c : ℝ) (f : X → ℝ) : P.mean (fun x => c*f x)=c*P.mean f := by
  simp only [mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Cross entropy against a positive subprobability bounds the entropy of the source. -/
theorem subprobability_bound (q : X → ℝ) (pos : ∀ x∈P.support,0<q x)
    (total : ∑ x∈P.support,q x≤1) : P.sourceEntropy ≤ P.mean (fun x => -log (q x)) := by
  have per (x : X) (hx : x∈P.support) :
      P.weight x*(-log (P.weight x))-P.weight x*(-log (q x))≤q x-P.weight x := by
    have pw := P.positive x hx
    have l := log_le_sub_one_of_pos (div_pos (pos x hx) pw)
    rw [log_div (pos x hx).ne' pw.ne'] at l
    have r := mul_le_mul_of_nonneg_right l pw.le
    simp only [sub_mul,div_mul_cancel₀ _ pw.ne',one_mul] at r
    linarith only [r]
  have h := sum_le_sum per
  simp only [sum_sub_distrib,P.total] at h
  unfold sourceEntropy mean
  linarith only [h,total]

#print axioms subprobability_bound
end Law
end
end Erdos478.WeightedInformation
