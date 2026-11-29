import Erdos722TwoColourSlopeIndex

/-! # Local separation of two colours on disjoint direction subspaces -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open FourSymbolTranslations (symbolDirection)
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def bitValue (a : S) (t : ZMod 2) : S := if t=0 then 0 else a
def pairBits (a : S) (s t : ZMod 2) := (bitValue a s,bitValue a t)
def testBit (i : Fin 3) (s t : ZMod 2) : ZMod 2 := ![s,t,s+t] i

def crosses (V : Finset (S×S)) (a : S) : Prop := ∃ s t, pairBits a s t∉V
instance (V : Finset (S×S)) (a : S) : Decidable (crosses V a) := by unfold crosses;infer_instance

def jointContrast (V : Finset (S×S)) (a b : S) (i : Fin 3) : Prop :=
  ∀ s t, (pairBits a s t∈V ∨ pairBits b s t∈V) → testBit i s t=0
instance (V : Finset (S×S)) (a b : S) (i : Fin 3) : Decidable (jointContrast V a b i) := by
  unfold jointContrast
  infer_instance

attribute [local instance 2000] Finset.decidableDforallFinset

/-- If two scalar colours each see an obstruction, one contrast obstructs both. -/
theorem common_contrast : ∀ V∈allowedPeriods,∀ a b : S,
    crosses V a → crosses V b → ∃ i : Fin 3,jointContrast V a b i := by
  decide +kernel

def baseContrast (B : Block d) (i : Fin 3) : Cube d :=
  ![site B 0+site B 1,site B 0+site B 2,site B 1+site B 2] i

theorem contrast_ne_zero (B : Block d) (i : Fin 3) : baseContrast B i≠0 := by
  have sep (j k : Fin 3) (ne : j≠k) : site B j+site B k≠0 := by
    intro eq
    have same : site B j=site B k := by
      funext t
      exact (show ∀ a b : ZMod 2,a+b=0 → a=b by decide) _ _ (congrFun eq t)
    exact ne (Fin.castSucc_injective _ ((siteOrder d B).injective (Subtype.ext same)))
  fin_cases i <;> exact sep _ _ (by decide)

theorem test_contrast (f : Module.Dual (ZMod 2) (Cube d)) (B : Block d) (i : Fin 3) :
    testBit i (f (baseContrast B 0)) (f (baseContrast B 1))=f (baseContrast B i) := by
  fin_cases i
  · rfl
  · rfl
  · change f (site B 0+site B 1)+f (site B 0+site B 2)=f (site B 1+site B 2)
    simp only [map_add]
    linear_combination (show ∀ a : ZMod 2,a+a=0 by decide) (f (site B 0))

private theorem symbol_bit (a : Fibre) (t : ZMod 2) :
    symbolDirection (t • a)=bitValue (symbolDirection a) t := by
  rcases (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) t with rfl|rfl <;>
    simp [bitValue,FourSymbolTranslations.symbol_direction_zero]

theorem probe_difference (B : Block d) (f : Module.Dual (ZMod 2) (Cube d)) (a : Fibre) :
    let t := restriction B (probe f a)
    differences (symbolDirection (t 0)) (symbolDirection (t 1)) (symbolDirection (t 2)) =
      pairBits (symbolDirection a) (f (baseContrast B 0)) (f (baseContrast B 1)) := by
  have read (j : Fin 3) : restriction B (probe f a) j=f (site B j) • a :=
    interpolate_probe f a _
  dsimp only
  unfold differences pairBits
  have add : ∀ (z : S) (x y : ZMod 2), bitValue z x ^^^ bitValue z y = bitValue z (x+y) := by decide +kernel
  simp only [read,symbol_bit,add,←map_add]
  rfl

#print axioms common_contrast
#print axioms probe_difference
end
end Erdos722.DiagonalPeriods
