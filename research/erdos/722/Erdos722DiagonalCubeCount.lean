import Erdos722DiagonalPeriodCounts

/-! # Counting diagonal-equivariant cubes from the square parameterization -/
namespace Erdos722.DiagonalPeriods

open LatinFillings

abbrev DiagonalCube := {q : Quasigroup // Diagonal q.val}
abbrev DiagonalSquare := {f : SquareTable // GoodSquare f}

theorem zero_slice (f : SquareTable) : fromSquare f 0 = f := by
  funext y z
  simp only [fromSquare,Fin.xor_zero,Fin.xor_comm (0:S),Fin.xor_zero]

def squareEquiv : DiagonalCube ≃ DiagonalSquare where
  toFun q := ⟨q.val.val 0,good_of_latin q.val q.prop⟩
  invFun f := ⟨⟨fromSquare f.val,latin_of_good f.prop⟩,diagonal_fromSquare f.val⟩
  left_inv q := Subtype.ext (Subtype.ext (recover q.val.val q.prop))
  right_inv f := Subtype.ext (zero_slice f.val)

def rowEquiv : DiagonalSquare ≃ {r // r ∈ diagonalCodes.toFinset} where
  toFun f := ⟨packSquare f.val,List.mem_toFinset.mpr (diagonal_listed f.prop)⟩
  invFun r := ⟨readSquare r.val,by
    have inList := List.mem_toFinset.mp r.prop
    simpa using (List.mem_filter.mp inList).2⟩
  left_inv f := Subtype.ext (read_pack f.val)
  right_inv r := Subtype.ext (squares_census.2.2 r.val (List.mem_toFinset.mp r.prop))

theorem diagonal_cube_count : Nat.card DiagonalCube = 112 := by
  rw [Nat.card_congr (squareEquiv.trans rowEquiv),Nat.card_eq_fintype_card,Fintype.card_coe]
  simpa only [List.toFinset_card_of_nodup squares_census.2.1] using squares_census.1

#print axioms squareEquiv
#print axioms rowEquiv
#print axioms diagonal_cube_count
end Erdos722.DiagonalPeriods
