import Erdos722LatinFixedDirections

/-! # A four-symbol Latin cube with no common nonzero shift with the zero-sum cube -/
namespace Erdos722.RigidityDistance
open Finset FourPoint LatinFillings PathTransport FourSymbolTranslations

private def table : Table :=
  ![
    ![![0,1,2,3],![1,2,3,0],![3,0,1,2],![2,3,0,1]],
    ![![2,3,1,0],![3,0,2,1],![1,2,0,3],![0,1,3,2]],
    ![![1,0,3,2],![2,1,0,3],![0,3,2,1],![3,2,1,0]],
    ![![3,2,0,1],![0,3,1,2],![2,1,3,0],![1,0,2,3]]]

/-- Each of the three lines through any table entry is a symbol permutation. -/
def separatingCube : Quasigroup := ⟨table,by
  change (∀ y z x x', table x y z=table x' y z → x=x') ∧
    (∀ x z y y', table x y z=table x y' z → y=y') ∧
    (∀ x y z z', table x y z=table x y z' → z=z')
  decide +kernel⟩

private theorem no_direction : ∀ i j k : S,
    (∀ a b c : S, table (a ^^^ i) (b ^^^ j) (c ^^^ k)=table a b c ^^^ ((i ^^^ j) ^^^ k)) →
      i=0 ∧ j=0 ∧ k=0 := by
  decide +kernel

private theorem direction_add (x y : Fibre) :
    symbolDirection (x+y) = symbolDirection x ^^^ symbolDirection y := by
  have cancel : ∀ a b c d : S, a ^^^ b=(a ^^^ c) ^^^ d → b=c ^^^ d := by decide +kernel
  apply cancel (symbols 0)
  have lift (z : Fibre) : symbols z=symbols 0 ^^^ symbolDirection z := by
    simpa only [zero_add] using symbols_add (0:Fibre) z
  rw [←lift,←lift,symbols_add]

theorem separating_fixed {t : Assignment} (sum : ∑ j, t j=0) (pres : fixedBy t separatingCube) : t=0 := by
  rw [Fin.sum_univ_four] at sum
  have last : t 3=t 0+t 1+t 2 := by
    calc t 3=0+t 3 := (zero_add _).symm
         _=(t 0+t 1+t 2+t 3)+t 3 := by rw [sum]
         _=_ := by rw [add_assoc,fibre_double,add_zero]
  have fixed := (fixed_table_iff ..).mp ((fibre_fixed_iff ..).mp pres)
  have l : symbolDirection (t 3)=(symbolDirection (t 0) ^^^ symbolDirection (t 1)) ^^^ symbolDirection (t 2) := by
    rw [last,direction_add,direction_add]
  obtain ⟨h₀,h₁,h₂⟩ := no_direction (symbolDirection (t 0)) (symbolDirection (t 1)) (symbolDirection (t 2))
    (fun a b c => by rw [←l];exact fixed a b c)
  have zero (v : Fibre) (h : symbolDirection v=0) : v=0 := symbolDirection.injective (h.trans symbol_direction_zero.symm)
  funext j
  fin_cases j
  · exact zero _ h₀
  · exact zero _ h₁
  · exact zero _ h₂
  · change t 3=0
    simp only [last,zero _ h₀,zero _ h₁,zero _ h₂,add_zero]

#print axioms separatingCube
#print axioms separating_fixed
end Erdos722.RigidityDistance
