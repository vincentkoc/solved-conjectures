import Erdos722ThreeColourPlanePlacement

/-! # Common directions and their three complementary scalar subspaces -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
variable {d : ℕ}
abbrev AxisSpace (d : ℕ) := Submodule (ZMod 2) (Cube d)
abbrev dim (A : AxisSpace d) := Module.finrank (ZMod 2) A

def axes (W : RowSpace d) (i : Fin 3) : AxisSpace d := ![firstSpace W,secondSpace W,diagonalSpace W] i
def common (W : RowSpace d) := firstSpace W⊓secondSpace W

theorem axes_pair (W : RowSpace d) (i j : Fin 3) (ne : i≠j) : axes W i⊓axes W j=common W := by
  obtain ⟨h,k⟩ := common_directions W
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (ne rfl).elim
    | rfl
    | exact h.symm
    | exact k.symm
    | exact inf_comm (secondSpace W) (firstSpace W)
    | exact (inf_comm (diagonalSpace W) (firstSpace W)).trans h.symm
    | exact (inf_comm (diagonalSpace W) (secondSpace W)).trans k.symm

theorem common_le (W : RowSpace d) (i : Fin 3) : common W≤axes W i := by
  obtain ⟨j,ne⟩ := (show ∀ i : Fin 3,∃ j,i≠j by decide) i
  rw [←axes_pair W i j ne]
  exact inf_le_left

theorem flat_axes {W : RowSpace d} (pure : purePart W=W) (v : Datum d) :
    (∀ i,Flat (primary i) (axes W i) v) ↔ Annihilates v W := by
  conv_rhs => rw [←pure]
  rw [purePart,annihilates_rows]
  exact ⟨fun h => ⟨h 0,h 1,h 2⟩,fun ⟨a,b,c⟩ i => by fin_cases i <;> assumption⟩

theorem slice_sup {K U D : AxisSpace d} (le : K≤U) (comp : IsCompl K D) :
    K ⊔ (D⊓U)=U := by rw [←sup_inf_assoc_of_le _ le,comp.sup_eq_top,top_inf_eq]

theorem sliced_rank {K U D : AxisSpace d} (le : K≤U) (comp : IsCompl K D) :
    dim K+dim (D⊓U)=dim U := by
  have dis : Disjoint K (D⊓U) := comp.disjoint.mono_right inf_le_left
  have rk := Submodule.finrank_sup_add_finrank_inf_eq K (D⊓U)
  rw [slice_sup le comp,dis.eq_bot,finrank_bot,add_zero] at rk
  exact rk.symm

theorem sliced_intersection {W : RowSpace d} {D L : AxisSpace d} (comp : IsCompl (common W) D)
    (le : L≤common W) {i j : Fin 3} (ne : i≠j) {A B : AxisSpace d}
    (ai : A≤axes W i) (bj : B≤axes W j) (cap : A≤L⊔D) : A⊓B≤L := by
  have k : A⊓B≤common W := axes_pair W i j ne ▸ inf_le_inf ai bj
  have h : (L⊔D)⊓common W=L := by
    rw [sup_inf_assoc_of_le _ le,comp.symm.inf_eq_bot,sup_bot_eq]
  exact h ▸ le_inf (inf_le_left.trans cap) k

theorem flat_sup (c : Fibre) (A B : AxisSpace d) (v : Datum d) :
    Flat c (A⊔B) v ↔ Flat c A v ∧ Flat c B v := by simp only [flat_iff,sup_le_iff]

theorem axes_rank {W : RowSpace d} (pure : purePart W=W) :
    Module.finrank (ZMod 2) W+dim (common W)=∑ i,dim (axes W i) := by
  have k : firstSpace W⊓secondSpace W⊓diagonalSpace W=common W :=
    inf_eq_left.mpr (common_le W 2)
  have rank := rows_rank (firstSpace W) (secondSpace W) (diagonalSpace W)
  rw [k,show rows (firstSpace W) (secondSpace W) (diagonalSpace W)=W from pure] at rank
  rw [Fin.sum_univ_three]
  exact rank

#print axioms sliced_intersection
#print axioms axes_rank
end
end Erdos722.ThreeColourRows
