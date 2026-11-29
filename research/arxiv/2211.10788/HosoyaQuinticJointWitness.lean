import HosoyaQuarticRootAction

/-! A split prime in the nontrivial real cyclotomic class. -/
namespace Arxiv.«2211.10788».QuinticJointLaw
open Polynomial Erdos478 Erdos478.FrobeniusCounts QuarticTests
noncomputable section
local instance : Fact (Nat.Prime 25309) := ⟨by norm_num⟩

private def entries (i : Test) : Fin (size i) → ZMod 25309 := match i with
  | .sourceCubic => ![5853,8265,11191]
  | .targetCubic => ![7874,8215,9220]
  | .imaginary => ![2868,22441]
  | .five => ![2681,22628]
  | .eleven => ![11160,14149]
  | .sourceQuartic => ![5453,10397,14912,19856]
  | .targetQuartic => ![10173,11494,13815,15136]

private theorem entry_roots (i : Test) (j : Fin (size i)) :
    (form (ZMod 25309) i).IsRoot (entries i j) := by
  cases i <;> fin_cases j <;>
    norm_num [entries,IsRoot,form,quadratic,biquadratic,CubicFields.sourceCubic,
      CubicFields.scaledTarget,eval_ofNat] <;> decide +kernel

private theorem entry_injective (i : Test) : Function.Injective (entries i) := by
  intro x y
  cases i <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem old_split_at_25309 (i : Test) :
    primeRoots (form ℤ i) 25309=size i := by
  apply le_antisymm ((primeRoots_le (form_monic _ _) (Fact.out : Nat.Prime 25309)).trans_eq (form_degree _ _))
  let embed (j : Fin (size i)) : RootPairs.solutions (form ℤ i) (ZMod 25309) :=
    ⟨entries i j,by simpa only [IsRoot.def,←eval_map,form_map] using entry_roots i j⟩
  simpa only [primeRoots,Nat.card_fin] using Nat.card_le_card_of_injective embed (fun x y h =>
    entry_injective i (congrArg Subtype.val h))

#print axioms old_split_at_25309
end
end Arxiv.«2211.10788».QuinticJointLaw
