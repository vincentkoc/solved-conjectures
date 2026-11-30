import Green24EndpointWindowStability

/-! # Sharpness of the two-window stability constant -/

namespace Green24EndpointSharpWindow

open Finset Green24AffineEndpointCount Green24EndpointWindowStability Green24EndpointRanks
open scoped Classical

def exampleSet : Finset ℤ := {0,1,2,4,6}

theorem sharp : (bad exampleSet).card=2 ∧ (missing exampleSet).card=1 := by
  have n : exampleSet.card=5 := by decide
  have sorted : exampleSet.sort = [0,1,2,4,6] :=
    exampleSet.sortedLT_sort.eq_of_mem_iff (by decide) (by simp [exampleSet])
  have e₀ : entry exampleSet 0=0 := by simp [entry,n,Finset.orderEmbOfFin_apply,sorted]
  have e₁ : entry exampleSet 1=1 := by simp [entry,n,Finset.orderEmbOfFin_apply,sorted]
  have e₂ : entry exampleSet 2=2 := by simp [entry,n,Finset.orderEmbOfFin_apply,sorted]
  have e₃ : entry exampleSet 3=4 := by simp [entry,n,Finset.orderEmbOfFin_apply,sorted]
  have e₄ : entry exampleSet 4=6 := by simp [entry,n,Finset.orderEmbOfFin_apply,sorted]
  have first : ¬ Regular exampleSet 0 := by simp [Regular,e₀,e₁,e₂,e₃]
  have second : ¬ Regular exampleSet 1 := by norm_num [Regular,e₁,e₂,e₃,e₄]
  have eq : bad exampleSet = {0,1} := by
    apply Finset.ext
    intro i
    simp only [bad,mem_filter,mem_range,n,mem_insert,mem_singleton]
    constructor
    · omega
    · rintro (rfl|rfl) <;> simp [first,second]
  rw [eq]
  exact ⟨by decide,by decide⟩

end Green24EndpointSharpWindow

#print axioms Green24EndpointSharpWindow.exampleSet
#print axioms Green24EndpointSharpWindow.sharp
