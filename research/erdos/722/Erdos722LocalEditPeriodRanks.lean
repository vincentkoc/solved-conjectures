import Erdos722LatinFixedDirections

/-! # A complete flag of common translation periods for order-four Latin replacements -/
namespace Erdos722.EditSpectrum
open Finset FourSymbolTranslations LatinFillings

/-- The first three shifts determine the fourth shift for an affine translation. -/
def Common (q : Table) (u : S×S×S) : Prop :=
  ∀ x y z : S, q (x ^^^ u.1) (y ^^^ u.2.1) (z ^^^ u.2.2)=q x y z ^^^ ((u.1 ^^^ u.2.1) ^^^ u.2.2)

instance (q : Table) (u : S×S×S) : Decidable (Common q u) := by unfold Common;infer_instance

private def tables : Fin 7 → Table := ![
  ![![![0,1,2,3],![1,2,3,0],![3,0,1,2],![2,3,0,1]],![![2,3,1,0],![3,0,2,1],![1,2,0,3],![0,1,3,2]],![![1,0,3,2],![2,1,0,3],![0,3,2,1],![3,2,1,0]],![![3,2,0,1],![0,3,1,2],![2,1,3,0],![1,0,2,3]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,1,0],![3,2,0,1]],![![1,0,3,2],![2,3,1,0],![3,2,0,1],![0,1,2,3]],![![3,2,0,1],![0,1,2,3],![1,0,3,2],![2,3,1,0]],![![2,3,1,0],![3,2,0,1],![0,1,2,3],![1,0,3,2]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]],![![2,3,0,1],![3,2,1,0],![0,1,3,2],![1,0,2,3]],![![1,0,3,2],![0,1,2,3],![3,2,1,0],![2,3,0,1]],![![3,2,1,0],![2,3,0,1],![1,0,2,3],![0,1,3,2]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]],![![1,0,3,2],![0,1,2,3],![3,2,1,0],![2,3,0,1]],![![2,3,0,1],![3,2,1,0],![0,1,3,2],![1,0,2,3]],![![3,2,1,0],![2,3,0,1],![1,0,2,3],![0,1,3,2]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]],![![1,0,3,2],![0,1,2,3],![3,2,1,0],![2,3,0,1]],![![2,3,0,1],![3,2,1,0],![1,0,3,2],![0,1,2,3]],![![3,2,1,0],![2,3,0,1],![0,1,2,3],![1,0,3,2]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]],![![1,0,3,2],![0,1,2,3],![3,2,1,0],![2,3,0,1]],![![3,2,1,0],![2,3,0,1],![1,0,3,2],![0,1,2,3]],![![2,3,0,1],![3,2,1,0],![0,1,2,3],![1,0,3,2]]],
  ![![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]],![![1,0,3,2],![0,1,2,3],![3,2,1,0],![2,3,0,1]],![![2,3,0,1],![3,2,1,0],![0,1,2,3],![1,0,3,2]],![![3,2,1,0],![2,3,0,1],![1,0,3,2],![0,1,2,3]]]]

private instance (q : Table) : Decidable (Latin q) := by unfold Latin Function.Injective;infer_instance

private theorem latin : ∀ i,Latin (tables i) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 12000000 in
  decide +kernel

def flagCube (i : Fin 7) : Quasigroup := ⟨tables i,latin i⟩

/-- Each step frees one binary coordinate, starting with the low bit of the third input. -/
def phase (i : Fin 6) (u : S×S×S) : ZMod 2 :=
  ![(u.2.2.val:ZMod 2),u.2.1.val,u.1.val,(u.2.2.val/2:ℕ),(u.2.1.val/2:ℕ),(u.1.val/2:ℕ)] i

def combine (u w : S×S×S) : S×S×S := (u.1 ^^^ w.1,u.2.1 ^^^ w.2.1,u.2.2 ^^^ w.2.2)

theorem phase_add : ∀ (i : Fin 6) (u w : S×S×S), phase i (combine u w)=phase i u+phase i w := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 12000000 in
  decide +kernel

theorem flag_step : ∀ (i : Fin 6) (u : S×S×S), Common (flagCube i.castSucc).val u ↔
    Common (flagCube i.succ).val u ∧ phase i u=0 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel

theorem flag_bottom : ∀ u : S×S×S, Common (flagCube 0).val u ↔ u=(0,0,0) := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem flag_top : ∀ u : S×S×S, Common (flagCube 6).val u := by
  set_option maxRecDepth 100000 in
  decide +kernel

#print axioms flag_step
#print axioms phase_add
#print axioms flag_bottom
#print axioms flag_top
end Erdos722.EditSpectrum
