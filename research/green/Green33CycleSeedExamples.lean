import Green33ProfileCountingFloor

/-! A seven-label seed has a forced triangle and two independent forced
pairs. Thus the all-cofactor lower bound can use every label of an odd seed. -/
namespace Green33ForcedCycles
open Finset Filter Green33StrictReduction Green33CycleProfiles
open scoped Pointwise

def sevenLabels : Fin 7 → ZMod (17 : ℕ+) := ![0,1,2,3,4,8,13]
def sevenSeed : Finset (ZMod (17 : ℕ+)) := {0,1,2,3,4,8,13}

private def sevenNext : Equiv.Perm (Fin 7) where
  toFun := ![1,6,5,4,3,2,0]
  invFun := ![6,0,5,4,3,2,1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem seven_strict : StrictCover sevenSeed := by
  unfold StrictCover
  decide +kernel

theorem seven_cycles : HasCycles (sumRows (M:=17) sevenLabels) := by
  refine ⟨sevenNext,?_⟩
  unfold Edge
  decide +kernel

theorem seven_optimum :
    (∀ (P:ℕ+) (B:Finset (ZMod ((17:ℕ+)*P))), B+B=univ → (∀ b∈B,reduction 17 P b∈sevenSeed) →
      7/Real.sqrt 17 ≤ B.card/Real.sqrt ((17:ℕ+)*P:ℕ+)) ∧
    ∀ ε:ℝ,0<ε → ∀ᶠ P:ℕ+ in atTop, ∃ B:Finset (ZMod ((17:ℕ+)*P)), StrictCover B ∧
      (∀ b∈B,reduction 17 P b∈sevenSeed) ∧ |(B.card:ℝ)/Real.sqrt ((17:ℕ+)*P:ℕ+)-7/Real.sqrt 17|<ε := by
  have inj : Function.Injective sevenLabels := by
    change ∀ i j:Fin 7,sevenLabels i=sevenLabels j→i=j
    decide +kernel
  have onto : ∀ a∈sevenSeed,∃ i,sevenLabels i=a := by decide +kernel
  have size : sevenSeed.card=7 := by decide +kernel
  have result := sharp_for_uniform_minimum (M:=17) sevenSeed seven_strict sevenLabels inj onto
    (by decide +kernel) (cycle_minimum seven_cycles)
  have root : (((17:ℕ+):ℕ):ℝ)=17 := by norm_num
  rw [size,Nat.cast_ofNat,root] at result
  exact result

#print axioms seven_strict
#print axioms seven_cycles
#print axioms seven_optimum
end Green33ForcedCycles
