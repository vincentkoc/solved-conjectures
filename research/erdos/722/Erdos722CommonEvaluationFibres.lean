import Erdos722MotionNormalizerOrder
import Erdos722LabelledGroupCoordinates

/-! # Recovering the common row space from its action on four-point fibres -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
variable {d : ℕ}

def rowFields (W : RowSpace d) : Set (Perm (Point d)) :=
  {n | ∃ v,Annihilates v W ∧ n=shift (interpolate v)}

theorem row_chart (g : Gauge d) (W : RowSpace d) (p : Perm (Point d)) :
    (labels g).permCongrHom p∈rowGroup g W ↔ p∈rowFields W := by
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨v,(readRows_kernel W v).mp h,(labels g).permCongrHom.injective
      (e.symm.trans (conjugate_shift g (interpolate v)).symm)⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨v,(readRows_kernel W v).mpr h,(conjugate_shift g (interpolate v)).symm⟩

theorem agrees_iff_common (W : RowSpace d) (x y : Cube d) :
    (∀ v,Annihilates v W → interpolate v x=interpolate v y) ↔ x+y∈common W := by
  have diff (v : Datum d) :
      rowForm v (x+y,0)=(evalAt x v+evalAt y v).1 ∧
      rowForm v (0,x+y)=(evalAt x v+evalAt y v).2 := by
    have e := delta_add v x y
    constructor
    · change slope (1,0) v (x+y)+slope (0,1) v 0=_
      rw [map_zero,add_zero]
      change dot (1,0) (evalAt (x+y) v)+dot (1,0) (evalAt 0 v)=_
      simpa [dot] using congrArg Prod.fst e
    · change slope (1,0) v 0+slope (0,1) v (x+y)=_
      rw [map_zero,zero_add]
      change dot (0,1) (evalAt (x+y) v)+dot (0,1) (evalAt 0 v)=_
      simpa [dot] using congrArg Prod.snd e
  change _ ↔ (x+y,0)∈W ∧ (0,x+y)∈W
  rw [←separates W,←separates W]
  constructor
  · intro same
    have z (v : Datum d) (h : Annihilates v W) : evalAt x v+evalAt y v=0 := by
      change interpolate v x+interpolate v y=0
      rw [same v h,fibre_double]
    exact ⟨fun v h => (diff v).1.trans (congrArg Prod.fst (z v h)),
      fun v h => (diff v).2.trans (congrArg Prod.snd (z v h))⟩
  · rintro ⟨h,k⟩ v hv
    have z : evalAt x v+evalAt y v=0 := Prod.ext ((diff v).1.symm.trans (h v hv))
      ((diff v).2.symm.trans (k v hv))
    change evalAt x v=evalAt y v
    calc _ = evalAt x v+(evalAt y v+evalAt y v) := by rw [fibre_double,add_zero]
         _ = _ := by rw [←add_assoc,z,zero_add]

#print axioms row_chart
#print axioms agrees_iff_common
end
end Erdos722.MotionNormalizer
