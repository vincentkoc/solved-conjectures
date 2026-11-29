import Erdos722DirectedCycleKernels
import Erdos722PlaneBlockDetectors

/-! # The three disjoint types among the 208 locally realizable plane kernels -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions

def simpleCode (a : CharCode) : Bool :=
  let lo := a.val &&& 21
  let hi := a.val &&& 42
  lo == 0 || hi == 0 || 2*lo == hi

theorem simple_code : ∀ a : CharCode,simpleCode a=true ↔ Simple (unpack a) := by
  decide +kernel

def twoSimple (a b : CharCode) : Bool :=
  let u := simpleCode a
  let v := simpleCode b
  let w := simpleCode (third a b)
  (u && v) || (u && w) || (v && w)

def PairCode (a b : CharCode) := ∃ i j : Fin 4,i≠j ∧ (a,b)=cycleCodes i j
instance (a b : CharCode) : Decidable (PairCode a b) := by unfold PairCode;infer_instance

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4096

theorem local_types : ∀ a b : CharCode,ordered a b → allowed a b≠0 →
    independentAxes a b=true ∨ twoSimple a b=true ∨ PairCode a b := by decide +kernel

theorem types_separate : ∀ a b : CharCode,ordered a b → allowed a b≠0 →
    (independentAxes a b=true → twoSimple a b=false) ∧
    (PairCode a b → independentAxes a b=false ∧ twoSimple a b=false) := by decide +kernel

theorem cycle_labels_injective : ∀ i j k l : Fin 4,i≠j → k≠l →
    cycleCodes i j=cycleCodes k l → i=k ∧ j=l := by decide +kernel

#print axioms local_types
#print axioms types_separate
end Erdos722.PlaneSpectrum