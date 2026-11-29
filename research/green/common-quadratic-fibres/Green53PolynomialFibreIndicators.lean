import Green53CommonShiftSteps

/-! # Indicators and degrees of the occupied fibres of a polynomial map -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U]

def gate (c z : F) : F := if c=1 then z else 1+z
theorem gate_nonzero (c z : F) : gate c z≠0 ↔ z=c := by decide +revert

theorem gate_degree (k : ℕ) {f : U → F} (h : Degree k f) (c : F) : Degree k (fun x => gate c (f x)) := by
  by_cases e : c=1
  · simpa [gate,e] using h
  · simpa [gate,e] using degree_complement h

theorem product_degree {ι : Type*} (g : ι → U → F) (k : ℕ) (I : Finset ι) (h : ∀ i∈I,Degree k (g i)) :
    Degree (k*I.card) (∏ i∈I,g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [prod_empty,card_empty,Nat.mul_zero];intro _;rfl
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm]
    exact degree_mul (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

def fibre_indicator {d : ℕ} (f : U → Fin d → F) (y : Fin d → F) : U → F :=
  ∏ i,fun x => gate (y i) (f x i)

theorem fibre_indicator_nonzero {d : ℕ} (f : U → Fin d → F) (y : Fin d → F) (x : U) :
    fibre_indicator f y x≠0 ↔ f x=y := by
  simp [fibre_indicator,Finset.prod_apply,Finset.prod_ne_zero_iff,gate_nonzero,funext_iff]

theorem fibre_indicator_degree {d k : ℕ} (f : U → Fin d → F) (deg : ∀ i,Degree k (fun x => f x i)) (y : Fin d → F) :
    Degree (k*d) (fibre_indicator f y) := by
  simpa [fibre_indicator] using product_degree (fun i x => gate (y i) (f x i)) k univ
    (fun i _ => gate_degree k (deg i) (y i))

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.gate
#print axioms Green53CommonShiftSpace.gate_nonzero
#print axioms Green53CommonShiftSpace.gate_degree
#print axioms Green53CommonShiftSpace.product_degree
#print axioms Green53CommonShiftSpace.fibre_indicator
#print axioms Green53CommonShiftSpace.fibre_indicator_nonzero
#print axioms Green53CommonShiftSpace.fibre_indicator_degree
