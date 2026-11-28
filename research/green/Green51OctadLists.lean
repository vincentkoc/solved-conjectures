import Green51CodePairEnergy
import Green51TwentyRelationLists

/-! # Computing the pair-incidence invariant from a list of octads -/

open Finset Green50Downsets Green50Sharp Green51SystematicChecks Green51SimplexSection
open Green51AffineCodeOrbits
namespace Green51TwentyCodeModels

def octads (k : Fin 21) : List ℕ :=
  ((List.finRange 128).map (row k)).filter (fun w => decide (bitCount w 20 = 8))

def listEnergy (words : List ℕ) : ℕ :=
  ∑ i : Fin 20, ∑ j : Fin 20, if i = j then 0 else
    (words.countP (fun w => w.testBit i.val && w.testBit j.val))^2

theorem listEnergy_eq (k : Fin 21) :
    energy (augmented (site k)).ker = listEnergy (octads k) := by
  classical
  rw [formula _ (code k)]
  simp only [code_apply,point_weight,listEnergy]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases eq : i=j
  · simp [eq]
  simp only [eq,if_false]
  congr 1
  rw [←List.toFinset_finRange 128,(List.nodup_finRange 128).card_eq_countP]
  rw [octads,List.countP_filter,List.countP_map]
  apply List.countP_congr
  intro u _
  cases a : (row k u).testBit i.val <;> cases b : (row k u).testBit j.val <;>
    simp [Function.comp_apply,point,a,b]

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.listEnergy_eq
