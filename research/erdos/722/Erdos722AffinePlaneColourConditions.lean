import Erdos722MonochromaticPlaneTables

/-! # Converting the three input colours into a linear condition on the entire plane -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def slope (c : Fibre) (v : Datum d) : Cube d →ₗ[ZMod 2] ZMod 2 where
  toFun x := dot c (evalAt x v)+dot c (evalAt 0 v)
  map_add' x y := by
    have a := interpolate_affine v x (0 : Cube d) y
    change MaximalMotions.interpolate v (x+0+y)=_ at a
    have eq := congrArg (dotHom c) a
    simp only [map_add,add_zero] at eq
    change dot c (MaximalMotions.interpolate v (x+y))+dot c (MaximalMotions.interpolate v 0)=
      (dot c (MaximalMotions.interpolate v x)+dot c (MaximalMotions.interpolate v 0))+
      (dot c (MaximalMotions.interpolate v y)+dot c (MaximalMotions.interpolate v 0))
    change dot c _=dot c _+dot c _+dot c _ at eq
    rw [eq]
    abel
  map_smul' a x := by
    rcases (show ∀ b : ZMod 2,b=0 ∨ b=1 by decide) a with rfl|rfl
    · simp only [zero_smul,map_zero]
      exact (show ∀ b : ZMod 2,b+b=0 by decide) _
    · simp

theorem flat_iff (c : Fibre) (v : Datum d) (U : Submodule (ZMod 2) (Cube d)) :
    Flat c U v ↔ U ≤ (slope c v).ker := by
  have test (x : Cube d) : x∈(slope c v).ker ↔ dot c (evalAt x v)=dot c (evalAt 0 v) :=
    (show ∀ a b : ZMod 2,a+b=0 ↔ a=b by decide) _ _
  exact ⟨fun h x hx => (test x).2 (h x hx), fun h x hx => (test x).1 (h hx)⟩

theorem block_colours (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    (c : Fibre) (v : Datum d) (origin : (0 : Cube d)∈B.val) :
    (∀ i,dot c (restriction B v i)=dot c (restriction B v 0)) ↔
      ∀ x∈B.val,x∈(slope c v).ker := by
  let a (j : Fin 4) := dot c (evalAt (siteOrder d B j).val v)
  have value (i : Fin 3) : a i.castSucc=dot c (restriction B v i) := rfl
  have sum : ∑ j,a j=0 := by
    have inside := (field_range g u hd _).mpr ⟨v,rfl⟩
    have eq := congrArg (dotHom c) (read_sum_zero inside B)
    simpa [a,map_sum,readBlock,field,evalAt,dotHom,dot] using eq
  have at_zero (x : Cube d) : x∈(slope c v).ker ↔ dot c (evalAt x v)=dot c (evalAt 0 v) :=
    (show ∀ y z : ZMod 2,y+z=0 ↔ y=z by decide) _ _
  constructor
  · intro first
    have eq (i : Fin 3) : a i.castSucc=a 0 := first i
    have one : a 1=a 0 := eq 1
    have two : a 2=a 0 := eq 2
    rw [Fin.sum_univ_four,one,two] at sum
    have last := (show ∀ b t : ZMod 2,b+b+b+t=0 → t=b by decide) _ _ sum
    have all (i : Fin 4) : a i=a 0 := by fin_cases i <;> first | rfl | exact one | exact two | exact last
    have fixed (x : Cube d) (hx : x∈B.val) : dot c (evalAt x v)=a 0 := by
      obtain ⟨j,hj⟩ := (siteOrder d B).surjective ⟨x,hx⟩
      simpa only [a,hj] using all j
    exact fun x hx => (at_zero x).2 ((fixed x hx).trans (fixed 0 origin).symm)
  · intro all i
    exact ((at_zero _).1 (all _ (siteOrder d B i.castSucc).prop)).trans
      ((at_zero _).1 (all _ (siteOrder d B 0).prop)).symm

#print axioms block_colours
#print axioms flat_iff
end
end Erdos722.SlopeEdits
