import Erdos722DisjointColourContrasts
import Erdos722FullVectorSlopeEdits

/-! # Slope equations read by a diagonal-equivariant table on a base block -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
open FourSymbolTranslations (symbolDirection)
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def observations (B : Block d) (v : Datum d) : S×S :=
  let t := restriction B v
  differences (symbolDirection (t 0)) (symbolDirection (t 1)) (symbolDirection (t 2))

private theorem read_xor : ∀ i : Fin 3,∀ a b c : S,
    DiagonalPeriods.direction i (differences a b c) = ![a ^^^ b,a ^^^ c,b ^^^ c] i := by
  decide +kernel

theorem contrast_code (B : Block d) (v : Datum d) (i : Fin 3) :
    DiagonalPeriods.direction i (observations B v)=
      symbolDirection (evalAt (baseContrast B i) v+evalAt 0 v) := by
  unfold observations
  rw [read_xor]
  have pair (j k : Fin 3) : symbolDirection (restriction B v j) ^^^ symbolDirection (restriction B v k)=
      symbolDirection (evalAt (site B j+site B k) v+evalAt 0 v) := by rw [delta_add,symbol_xor];rfl
  fin_cases i <;> first | exact pair 0 1 | exact pair 0 2 | exact pair 1 2

theorem contrast_colour {w : S} (hw : w≠0) :
    ∃ c : Fibre,c≠0 ∧ ∀ (B : Block d) (v : Datum d) (i : Fin 3),
      (DiagonalPeriods.direction i (observations B v)=0 ∨ DiagonalPeriods.direction i (observations B v)=w) ↔
        slope c v (baseContrast B i)=0 := by
  obtain ⟨a,rfl⟩ := symbolDirection.surjective w
  have na : a≠0 := fun h => hw (h ▸ FourSymbolTranslations.symbol_direction_zero)
  obtain ⟨c,nc,h⟩ := (show ∀ a : Fibre,a≠0 → ∃ c : Fibre,c≠0 ∧ ∀ x : Fibre,
    (x=0 ∨ x=a) ↔ dot c x=0 by decide +kernel) a na
  refine ⟨c,nc,fun B v i => ?_⟩
  rw [contrast_code,←FourSymbolTranslations.symbol_direction_zero,Equiv.apply_eq_iff_eq,
    Equiv.apply_eq_iff_eq,h,colour_delta]

/-- One table can read a scalar direction, two directions in the same colour,
or the whole fibre in one direction. -/
inductive TableTest (d : ℕ) where
  | free
  | scalar (colour : Fibre) (dir : Cube d)
  | plane (colour : Fibre) (left right : Cube d)
  | vector (dir : Cube d)

def TableTest.Pass : TableTest d → Datum d → Prop
  | .free, _ => True
  | .scalar c x,v => slope c v x=0
  | .plane c x y,v => slope c v x=0 ∧ slope c v y=0
  | .vector x,v => slope (1,0) v x=0 ∧ slope (0,1) v x=0

theorem local_test (B : Block d) (q : Quasigroup) (h : Diagonal q.val) :
    ∃ t : TableTest d,∀ v,Period q (restriction B v) ↔ t.Pass v := by
  have mem := square_periods (good_of_latin q h)
  simp only [allowedPeriods,mem_union,mem_singleton,mem_image,mem_univ,true_and,
    mem_erase, and_true,mem_product] at mem
  have obs (v : Datum d) : Period q (restriction B v) ↔ observations B v∈DiagonalPeriods.periods (q.val 0) :=
    word_period_iff q h _
  rcases mem with ((all|⟨i,eq⟩)|⟨w,nw,eq⟩)|⟨⟨i,w⟩,nw,eq⟩
  · exact ⟨.free,fun v => (obs v).trans (by simp [all,TableTest.Pass])⟩
  · refine ⟨.vector (baseContrast B i),fun v => (obs v).trans ?_⟩
    rw [←eq]
    simp only [directionKernel,mem_filter,mem_univ,true_and,contrast_code,
      ←FourSymbolTranslations.symbol_direction_zero,Equiv.apply_eq_iff_eq,TableTest.Pass,←colour_delta]
    exact (show ∀ x : Fibre,x=0 ↔ dot (1,0) x=0 ∧ dot (0,1) x=0 by decide) _
  · obtain ⟨c,_,test⟩ := contrast_colour (d:=d) nw
    refine ⟨.plane c (baseContrast B 0) (baseContrast B 1),fun v => (obs v).trans ?_⟩
    rw [←eq]
    simp only [colourKernel,mem_filter,mem_univ,true_and,TableTest.Pass]
    exact and_congr (test B v 0) (test B v 1)
  · obtain ⟨c,_,test⟩ := contrast_colour (d:=d) nw
    refine ⟨.scalar c (baseContrast B i),fun v => (obs v).trans ?_⟩
    rw [←eq]
    simpa only [lineKernel,mem_filter,mem_univ,true_and,TableTest.Pass] using test B v i

#print axioms contrast_code
#print axioms contrast_colour
#print axioms local_test
end
end Erdos722.ThreeColourRows
