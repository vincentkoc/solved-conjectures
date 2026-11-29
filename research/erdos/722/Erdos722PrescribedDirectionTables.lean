import Erdos722DiagonalWordPeriods
import Erdos722AvailableAffineEdits

/-! # Tables that force a prescribed directional difference on an affine block -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open FourSymbolTranslations (symbolDirection)
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def coordSymbol (j : Fin 4) (a b c : S) := ![a,b,c,(a ^^^ b) ^^^ c] j

theorem coord_code (j : Fin 4) (v : Word) :
    symbolDirection (coordinate j v)=coordSymbol j (symbolDirection (v 0)) (symbolDirection (v 1))
      (symbolDirection (v 2)) := by
  fin_cases j <;> first | rfl | exact (symbol_xor _ _).trans (congrArg (fun t => t ^^^ _) (symbol_xor ..))

theorem pair_codes : ∀ j k : Fin 4,j≠k → ∃ i : Fin 3,∀ a b c : S,
    DiagonalPeriods.direction i (differences a b c) = coordSymbol j a b c ^^^ coordSymbol k a b c := by
  decide +kernel

theorem pair_table (j k : Fin 4) (ne : j≠k) :
    ∃ q : Quasigroup,∀ v : Word,Period q v ↔ coordinate j v+coordinate k v=0 := by
  obtain ⟨i,test⟩ := pair_codes j k ne
  have valid : directionKernel i∈allowedPeriods := by
    apply mem_union_left
    apply mem_union_left
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  obtain ⟨q,diag,eq⟩ := realize_periods valid
  refine ⟨q,fun v => ?_⟩
  rw [word_period_iff q diag,eq]
  simp only [directionKernel,mem_filter,mem_univ,true_and,test,←coord_code,←symbol_xor,
    ←FourSymbolTranslations.symbol_direction_zero,Equiv.apply_eq_iff_eq]

theorem delta_add (v : Datum d) (x y : Cube d) :
    evalAt (x+y) v+evalAt 0 v=evalAt x v+evalAt y v := by
  have h := interpolate_affine v x (0 : Cube d) y
  change MaximalMotions.interpolate v (x+0+y)=_ at h
  simp only [add_zero] at h
  change MaximalMotions.interpolate v (x+y)+MaximalMotions.interpolate v 0 = _
  rw [h]
  change _ = MaximalMotions.interpolate v x + MaximalMotions.interpolate v y
  linear_combination fibre_double (MaximalMotions.interpolate v 0)

theorem block_pair_table (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (B : Block d) {x : Cube d} (hx : x∈directionsOf B) (nx : x≠0) :
    ∃ q : Quasigroup,∀ v : Datum d,Period q (restriction B v) ↔ evalAt x v+evalAt 0 v=0 := by
  obtain ⟨⟨a,b⟩,ab,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  obtain ⟨j,ej⟩ := (siteOrder d B).surjective ⟨a,ha⟩
  obtain ⟨k,ek⟩ := (siteOrder d B).surjective ⟨b,hb⟩
  have nej : j≠k := by
    rintro rfl
    have eq : a=b := congrArg Subtype.val (ej.symm.trans ek)
    apply nx
    rw [eq]
    funext i
    exact (show ∀ t : ZMod 2,t+t=0 by decide) _
  obtain ⟨q,ok⟩ := pair_table j k nej
  exact ⟨q,fun v => by rw [ok,block_coordinates hd g u,block_coordinates hd g u,ej,ek,delta_add]⟩

#print axioms pair_table
#print axioms block_pair_table
end
end Erdos722.DiagonalPeriods
