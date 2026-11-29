import Erdos722CanonicalSlopeAxes

/-! # Edit budget and parity of the three complementary ranks -/
namespace Erdos722.ThreeColourRows

open FourPoint QuadCompletion SlopeEdits Finset
noncomputable section
variable {d : ℕ}

def rowCost (W : RowSpace d) : ℕ :=
  if common W=⊥ then ∑ i,(dim (axes W i)+1)/2 else (Module.finrank (ZMod 2) W+1)/2

theorem rowCost_le (hd : 3≤d) (W : RowSpace d) : rowCost W≤d := by
  unfold rowCost
  split
  · rename_i bot
    have bound (i j : Fin 3) (ne : i≠j) : dim (axes W i)+dim (axes W j)≤d := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (axes W i) (axes W j)
      rw [axes_pair W i j ne,bot,finrank_bot,add_zero] at h
      rw [dim,dim,←h]
      simpa [Cube] using (axes W i⊔axes W j).finrank_le
    have a := bound 0 1 (by decide)
    have b := bound 1 2 (by decide)
    have c := bound 0 2 (by decide)
    rw [Fin.sum_univ_three]
    omega
  · have h : Module.finrank (ZMod 2) W≤d+d := by simpa [Row,Cube,Module.finrank_prod] using W.finrank_le
    omega

/-- Excluding one colour leaves two odd complementary ranks whenever separate rounding wastes an edit. -/
theorem parity_pair (r : Fin 3 → ℕ)
    (h : (∑ i,(r i+1)/2)≠((∑ i,r i)+1)/2) :
    ∃ unusedColour : Fin 3,(∑ i,((r i+(if i=unusedColour then 0 else 1))+1)/2)=((∑ i,r i)+1)/2+1 := by
  simp only [Fin.sum_univ_three] at h ⊢
  by_contra! fail
  have a := fail 0
  have b := fail 1
  have c := fail 2
  simp (config := {decide := true}) only [ite_true,ite_false,add_zero] at a b c
  omega

theorem complementary_ranks {W : RowSpace d} (pure : purePart W=W) {D : AxisSpace d}
    (comp : IsCompl (common W) D) :
    Module.finrank (ZMod 2) W=2*dim (common W)+∑ i,dim (D⊓axes W i) := by
  have h := axes_rank pure
  have rank (i) := sliced_rank (common_le W i) comp
  rw [Fin.sum_univ_three] at h ⊢
  have a := rank 0
  have b := rank 1
  have c := rank 2
  omega

#print axioms rowCost_le
#print axioms parity_pair
#print axioms complementary_ranks
end
end Erdos722.ThreeColourRows
