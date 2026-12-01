import Erdos478DyadicMultiplicityKernels
import Erdos478SharedGeneratingFunctionReads

/-! Expand a multiplicity indicator into a short finite sum of generating
function values; the same coefficients act on the sampled values. -/
namespace Erdos478.MultiplicitySamples
open Finset Polynomial

noncomputable def atomWeight (j M i : ℕ) := (cardinalPoly j).coeff i/(node j)^M

noncomputable def extractAtom (j M : ℕ) (v : ℝ → ℝ) :=
  ∑ i∈range ((cardinalPoly j).natDegree+1),atomWeight j M i*v (node (M+i))

noncomputable def amplification (j M : ℕ) :=
  ∑ i∈range ((cardinalPoly j).natDegree+1),|atomWeight j M i|

theorem node_exchange (n a : ℕ) : (node a)^n=(node n)^a := by
  unfold node
  rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem kernel_expansion (j M n : ℕ) :
    atomKernel j M n=extractAtom j M (fun z ↦ z^n) := by
  rw [atomKernel,eval_eq_sum_range,extractAtom,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [node_exchange n (M+i),pow_add,div_pow,atomWeight]
  ring

theorem extraction_error (j M : ℕ) (u v : ℝ → ℝ) (e : ℝ)
    (bound : ∀ i∈range ((cardinalPoly j).natDegree+1),|u (node (M+i))-v (node (M+i))|≤e) :
    |extractAtom j M u-extractAtom j M v|≤amplification j M*e := by
  rw [extractAtom,extractAtom,←sum_sub_distrib,amplification,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (bound i hi) (abs_nonneg _)

variable {α β : Type*} [DecidableEq β]

def multiplicity (V : Finset α) (Y : Finset β) (f : α → β) (j : ℕ) :=
  (Y.filter (fun y ↦ (V.filter (fun i ↦ f i=y)).card=j)).card

theorem population_extraction (V : Finset α) (Y : Finset β) (f : α → β) (j M : ℕ) :
    extractAtom j M (populationTransform V Y f)=∑ y∈Y,atomKernel j M (V.filter (fun i ↦ f i=y)).card := by
  simp only [kernel_expansion,extractAtom,populationTransform,mul_sum]
  exact sum_comm

theorem population_atom_bias (V : Finset α) (Y : Finset β) (f : α → β) (j M : ℕ) {e : ℝ}
    (ok : ∀ n : ℕ,|atomKernel j M n-(if n=j then 1 else 0)|≤e) :
    |extractAtom j M (populationTransform V Y f)-(multiplicity V Y f j:ℝ)|≤Y.card*e := by
  rw [population_extraction]
  have num : (multiplicity V Y f j:ℝ)=∑ y∈Y,(if (V.filter (fun i ↦ f i=y)).card=j then (1:ℝ) else 0) := by
    simp only [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,multiplicity]
  rw [num,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ ↦ ok _).trans_eq (by simp))

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.atomWeight
#print axioms Erdos478.MultiplicitySamples.extractAtom
#print axioms Erdos478.MultiplicitySamples.amplification
#print axioms Erdos478.MultiplicitySamples.node_exchange
#print axioms Erdos478.MultiplicitySamples.kernel_expansion
#print axioms Erdos478.MultiplicitySamples.extraction_error
#print axioms Erdos478.MultiplicitySamples.multiplicity
#print axioms Erdos478.MultiplicitySamples.population_extraction
#print axioms Erdos478.MultiplicitySamples.population_atom_bias
