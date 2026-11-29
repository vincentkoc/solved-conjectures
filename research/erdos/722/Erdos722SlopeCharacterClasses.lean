import Erdos722IntrinsicCommonDimension

/-! # Nonzero evaluation characters and the cosets of the three direction spaces -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
variable {d : ℕ}

def value (v : Datum d) (x : Cube d) (i : Fin 3) := dot (primary i) (interpolate v x)

def SameValue (W : RowSpace d) (x : Cube d) (i : Fin 3) (y : Cube d) (j : Fin 3) :=
  ∀ v,Annihilates v W → value v x i=value v y j

theorem colourRow_mem (W : RowSpace d) (x : Cube d) (i : Fin 3) :
    colourRow (primary i) x∈W ↔ x∈axes W i := by
  fin_cases i <;> simp [colourRow,primary,axes,firstSpace,secondSpace,diagonalSpace]

theorem value_diff (v : Datum d) (i : Fin 3) (x y : Cube d) :
    rowForm v (colourRow (primary i) (x+y))=value v x i+value v y i := by
  rw [rowForm_colour]
  change dotHom (primary i) (evalAt (x+y) v)+dotHom (primary i) (evalAt 0 v)=_
  rw [←map_add,delta_add,map_add]
  rfl

theorem same_value_iff (W : RowSpace d) (x : Cube d) (i : Fin 3) (y : Cube d) (j : Fin 3) :
    SameValue W x i y j ↔ i=j ∧ x+y∈axes W i := by
  have test (a : Fibre) : Annihilates (d:=d) (fun _ => a) W := by simp [Annihilates,constants_zero]
  have distinguish : ∀ i j : Fin 3,(∀ a, dot (primary i) a=dot (primary j) a) → i=j := by decide +kernel
  constructor
  · intro h
    have ij : i=j := distinguish i j fun a => by
      simpa only [value,interpolate_const] using h _ (test a)
    subst j
    refine ⟨rfl,(colourRow_mem W _ i).mp ((separates W _).mp ?_)⟩
    intro v hv
    rw [value_diff,h v hv,CharTwo.add_self_eq_zero]
  · rintro ⟨rfl,mem⟩ v hv
    have zero := (separates W _).mpr ((colourRow_mem W _ i).mpr mem) v hv
    rw [value_diff] at zero
    exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero (value v y i)).symm)

local instance : Fintype Colour := fintypePerm

private theorem dual_exists : ∀ s : Colour,∃ r : Colour,∀ i a,
    dot (primary (r i)) (move s a)=dot (primary i) a := by decide +kernel

def dualColour (s : Colour) : Colour := Classical.choose (dual_exists s)

theorem dual_apply (s : Colour) (i : Fin 3) (a : Fibre) :
    dot (primary (dualColour s i)) (move s a)=dot (primary i) a := Classical.choose_spec (dual_exists s) i a

#print axioms colourRow_mem
#print axioms same_value_iff
#print axioms dual_apply
end
end Erdos722.MotionNormalizer
