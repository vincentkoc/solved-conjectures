import Erdos722ThreeColourRowRank
import Erdos722TwoColourSlopeIndex

/-! # The slope pairing for all three colours and separation of row spaces -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
variable {d : ℕ}

abbrev Row (d : ℕ) := Cube d × Cube d
abbrev RowSpace (d : ℕ) := Submodule (ZMod 2) (Row d)

def rowForm (v : Datum d) : Module.Dual (ZMod 2) (Row d) :=
  (slope (1,0) v).coprod (slope (0,1) v)

def colourRow (c : Fibre) (x : Cube d) : Row d := (c.1 • x,c.2 • x)

theorem rowForm_colour (v : Datum d) (c : Fibre) (x : Cube d) :
    rowForm v (colourRow c x)=slope c v x := by
  change slope (1,0) v (c.1 • x)+slope (0,1) v (c.2 • x)=_
  simp only [map_smul,smul_eq_mul]
  change _*(dot (1,0) (evalAt x v)+dot (1,0) (evalAt 0 v))+
    _*(dot (0,1) (evalAt x v)+dot (0,1) (evalAt 0 v))=
      dot c (evalAt x v)+dot c (evalAt 0 v)
  simp [dot]
  ring

theorem rowForm_onto : Function.Surjective (rowForm (d:=d)) := by
  intro f
  let U : Submodule (ZMod 2) (Cube d) := ⊤
  let a := f.comp (LinearMap.inl (ZMod 2) (Cube d) (Cube d))
  let b := f.comp (LinearMap.inr (ZMod 2) (Cube d) (Cube d))
  obtain ⟨v,h⟩ := paired_onto (show ((1,0):Fibre)≠0 by decide)
    (show ((0,1):Fibre)≠0 by decide) (by decide) U U (a.comp U.subtype,b.comp U.subtype)
  refine ⟨v,LinearMap.ext fun ⟨x,y⟩ => ?_⟩
  have one : slope (1,0) v x=f (x,0) := LinearMap.congr_fun (congrArg Prod.fst h) (⟨x,trivial⟩ : U)
  have two : slope (0,1) v y=f (0,y) := LinearMap.congr_fun (congrArg Prod.snd h) (⟨y,trivial⟩ : U)
  change slope (1,0) v x+slope (0,1) v y=f (x,y)
  rw [one,two,←map_add]
  simp

def Annihilates (v : Datum d) (W : RowSpace d) := W≤(rowForm v).ker

theorem separates (W : RowSpace d) (p : Row d) :
    (∀ v,Annihilates v W → rowForm v p=0) ↔ p∈W := by
  constructor
  · contrapose!
    intro hp
    obtain ⟨f,nz,zero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
    obtain ⟨v,rfl⟩ := rowForm_onto f
    refine ⟨v,fun x hx => ?_,nz⟩
    have mem := Submodule.mem_map_of_mem (f:=rowForm v) hx
    rwa [zero,Submodule.mem_bot] at mem
  · exact fun h v hv => hv h

theorem annihilator_injective {W Z : RowSpace d} (h : ∀ v, Annihilates v W ↔ Annihilates v Z) :
    W=Z := by
  ext x
  rw [←separates W,←separates Z]
  simp_rw [h]

#print axioms rowForm_colour
#print axioms rowForm_onto
#print axioms separates
#print axioms annihilator_injective
end
end Erdos722.ThreeColourRows
