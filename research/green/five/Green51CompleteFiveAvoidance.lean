import Green51CompleteFiveDirections

/-! # The largest avoiding set for the complete five-point graph -/

namespace Green51CompleteFive
open Finset Green53ParityThreshold Green51CriticalColours
open scoped Classical Pointwise

theorem triangle : ∀ a b c:V,a≠b → a≠c → b≠c →
    a+b∈edges ∨ a+c∈edges ∨ b+c∈edges := by decide +kernel

theorem maximal_pair (A:Finset V) (avoid:∀ d∈edges,d∉A+A) : A.card≤2 := by
  by_contra! large
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp large
  rcases triangle a b c ab ac bc with e|e|e
  · exact avoid _ e (add_mem_add ha hb)
  · exact avoid _ e (add_mem_add ha hc)
  · exact avoid _ e (add_mem_add hb hc)

theorem attained : ∃ A:Finset V,A.card=2 ∧ ∀ d∈edges,d∉A+A := by
  refine ⟨{0,fun _ => 1},?_⟩
  decide +kernel
end Green51CompleteFive
#print axioms Green51CompleteFive.triangle
#print axioms Green51CompleteFive.maximal_pair
#print axioms Green51CompleteFive.attained
