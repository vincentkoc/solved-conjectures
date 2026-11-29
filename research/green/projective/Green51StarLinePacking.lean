import Green51ParityBinPacking

/-! # Packing Fano lines with prescribed multiplicities -/

namespace Green51AffineRows
open Finset
def ray (z:Row) (a:Axis) := axisCol a (!(hit (axisCol a false) z))
def star (z:Row) (c:Col) : ℕ := if 2≤c.val ∧ hit c z then 1 else 0
def line (z:Row) (l:Axis) (c:Col) : ℕ :=
  if ∃ a:Axis,c=ray z a ∧ hit (axisCol a false) (⟨l.val+1,by omega⟩:Row)=false then 1 else 0

theorem star_cover (z:Row) : Cover (star z) := by revert z;unfold Cover;decide +kernel
theorem line_cover (z:Row) (l:Axis) : Cover (line z l) := by revert z l;unfold Cover;decide +kernel
theorem one_cover : Cover (atom 1) := by intro r;rw [mass_atom,hit_one];rfl
theorem star_mass : ∀ z r,mass (star z) r=if z=r then 7 else 3 := by decide +kernel

def four (z:Row) : List Cell := [line z 0+2 • atom (ray z 0),line z 2,line z 4,line z 6]
def seven (z:Row) : List Cell := (List.finRange 7).map (line z)

theorem four_sum (z:Row) : (four z).sum=2 • star z := by
  funext c;revert z c;decide +kernel
theorem seven_sum (z:Row) : (seven z).sum=3 • star z := by
  funext c;revert z c;decide +kernel
theorem star_two (z:Row) : Packed (2 • star z) 4 := by
  refine ⟨four z,four_sum z,rfl,?_⟩
  have f : ∀ (z:Row) (r:Row),mass (line z 0+2 • atom (ray z 0)) r%2=1 := by decide +kernel
  intro W h
  simp only [four,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact f z
  all_goals apply line_cover

theorem star_three (z:Row) : Packed (3 • star z) 7 := by
  refine ⟨seven z,seven_sum z,by simp [seven],?_⟩
  intro W mem
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  exact line_cover _ _

def tiles (t:ℕ) := 7*(t/3)+(if t%3=0 then 0 else if t%3=1 then 1 else 4)

theorem star_pack (z:Row) (t:ℕ) : Packed (t • star z) (tiles t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases low:t<3
    · interval_cases t
      · simpa [tiles] using packed_zero
      · simpa [tiles] using packed_one (star_cover z)
      · exact star_two z
    · have c := packed_add (ih (t-3) (by omega)) (star_three z)
      have eq : (t-3)+3=t := by omega
      have mod : (t-3)%3=t%3 := by omega
      have s : tiles (t-3)+7=tiles t := by unfold tiles;rw [mod]; omega
      rwa [←add_nsmul,eq,s] at c
end Green51AffineRows

#print axioms Green51AffineRows.ray
#print axioms Green51AffineRows.star
#print axioms Green51AffineRows.line
#print axioms Green51AffineRows.star_cover
#print axioms Green51AffineRows.line_cover
#print axioms Green51AffineRows.one_cover
#print axioms Green51AffineRows.star_mass
#print axioms Green51AffineRows.four
#print axioms Green51AffineRows.seven
#print axioms Green51AffineRows.four_sum
#print axioms Green51AffineRows.seven_sum
#print axioms Green51AffineRows.star_two
#print axioms Green51AffineRows.star_three
#print axioms Green51AffineRows.tiles
#print axioms Green51AffineRows.star_pack
