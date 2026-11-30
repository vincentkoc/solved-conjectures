import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A reciprocal upper bound for the surviving product of independent local factors. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Finset
noncomputable section

theorem survival_budget {ι : Type*} (S : Finset ι) (b : ι → ℝ) (hb : ∀ i∈S, 0≤b i ∧ b i≤1) :
    (1+∑ i∈S,b i)*(∏ i∈S,(1-b i))≤1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have rest (i) (hi : i∈S) := hb i (mem_insert_of_mem hi)
    have h := ih rest
    have ox := hb x (mem_insert_self ..)
    let t := ∑ i∈S,b i
    let w := ∏ i∈S,(1-b i)
    have tp : 0≤t := sum_nonneg (fun i hi => (rest i hi).1)
    have wp : 0≤w := prod_nonneg (fun i hi => sub_nonneg.mpr (rest i hi).2)
    rw [sum_insert hx,prod_insert hx]
    change (1+(b x+t))*((1-b x)*w)≤1
    calc (1+(b x+t))*((1-b x)*w) = (1+t)*w - w*b x*(t+b x) := by ring
         _ ≤ (1+t)*w := sub_le_self _ (mul_nonneg (mul_nonneg wp ox.1) (add_nonneg tp ox.1))
         _ ≤ 1 := h

theorem small_product {ι : Type*} (S : Finset ι) (b : ι → ℝ) (hb : ∀ i∈S, 0≤b i ∧ b i≤1)
    {ε : ℝ} (hε : 0 < ε) (large : ε⁻¹ < ∑ i∈S,b i) : (∏ i∈S,(1-b i)) < ε := by
  have h := survival_budget S b hb
  have prem : 1 < ε*(1+∑ i∈S,b i) := by
    have := (inv_lt_iff_one_lt_mul₀ hε).mp large
    linarith
  have pos : 0 < 1+∑ i∈S,b i := by linarith [sum_nonneg (fun i hi => (hb i hi).1)]
  apply (lt_of_mul_lt_mul_left (a:=1+∑ i∈S,b i) _ pos.le)
  linarith [mul_comm ε (1+∑ i∈S,b i)]

#print axioms small_product
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
