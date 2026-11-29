import Erdos722IntrinsicAxisProfile
import Erdos722CommonTripleEquivalence
import Erdos722RealizedSlopeEquivalence

/-! # The complete unmarked conjugacy criterion for attainable full point groups -/
namespace Erdos722.MotionNormalizer
open Equiv Finset Module FourPoint LatinFillings MaximalMotions EditSpectrum IndexTwoMotions QuadSwitch PathTransport
  SlopeEdits DiagonalPeriods ThreeColourRows SlopeCensus
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def Matches (W Z : RowSpace d) :=
  dim (common W)=dim (common Z) ∧
  (∃ r : Colour,∀ i,dim (axes W i)=dim (axes Z (r i))) ∧ dim (axisSpan W)=dim (axisSpan Z)

private theorem reorder (Z : RowSpace d) (r : Colour) :
    axes Z (r 0)⊔(axes Z (r 1)⊔axes Z (r 2))=axisSpan Z := by
  have incl (i : Fin 3) : axes Z (r i)≤axisSpan Z := by
    generalize r i=j
    fin_cases j
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  apply le_antisymm (sup_le (incl 0) (sup_le (incl 1) (incl 2)))
  have rev (i : Fin 3) : axes Z i≤axes Z (r 0)⊔(axes Z (r 1)⊔axes Z (r 2)) := by
    obtain ⟨i,rfl⟩ := r.surjective i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_left.trans le_sup_right
    · exact le_sup_right.trans le_sup_right
  exact sup_le (rev 0) (sup_le (rev 1) (rev 2))

theorem matched_conjugator {W Z : RowSpace d} (pw : purePart W=W) (pz : purePart Z=Z) (h : Matches W Z) :
    ∃ e : Perm (Point d),e∈Subgroup.normalizer (fields d) ∧ Conjugates e (rowFields W) (rowFields Z) := by
  obtain ⟨core,⟨r,dim⟩,span⟩ := h
  obtain ⟨l,hl⟩ := TripleEquivalence.match_common (axes W) (fun i => axes Z (r i))
    (common_le W) (fun i => common_le Z (r i)) (axes_pair W)
    (fun i j ne => axes_pair Z (r i) (r j) (r.injective.ne ne)) rfl core dim (by rw [reorder];exact span)
  exact realization pw pz r l hl

private def Transfers {A B : Type*} (e : A ≃ B) (S : Set (Perm A)) (T : Set (Perm B)) :=
  ∀ n,n∈S ↔ e.permCongrHom n∈T

private theorem transfers_trans {A B C : Type*} {e : A ≃ B} {f : B ≃ C}
    {S : Set (Perm A)} {T : Set (Perm B)} {U : Set (Perm C)}
    (h : Transfers e S T) (k : Transfers f T U) : Transfers (e.trans f) S U := by
  intro n
  exact (h n).trans (k _)

private theorem transfers_symm {A B : Type*} {e : A ≃ B} {S : Set (Perm A)} {T : Set (Perm B)}
    (h : Transfers e S T) : Transfers e.symm T S := by
  intro n
  obtain ⟨n,rfl⟩ := e.permCongrHom.surjective n
  exact (h n).symm.trans (by rw [←Equiv.permCongrHom_symm,MulEquiv.symm_apply_apply])

theorem coord_conjugacy (g g' : Gauge d) (W Z : RowSpace d) :
    (∃ e : Perm (Fin (4*2^d)),Conjugates e (rowGroup g W) (rowGroup g' Z)) ↔
    ∃ e : Perm (Point d),Conjugates e (rowFields W) (rowFields Z) := by
  have a : Transfers (labels g) (rowFields W) (rowGroup g W) := fun n => (row_chart g W n).symm
  have b : Transfers (labels g') (rowFields Z) (rowGroup g' Z) := fun n => (row_chart g' Z n).symm
  constructor
  · rintro ⟨e,h⟩
    exact ⟨((labels g).trans e).trans (labels g').symm,transfers_trans (transfers_trans a (show Transfers e _ _ from h)) (transfers_symm b)⟩
  · rintro ⟨e,h⟩
    exact ⟨((labels g).symm.trans e).trans (labels g'),transfers_trans (transfers_trans (transfers_symm a) (show Transfers e _ _ from h)) b⟩

theorem conjugacy_iff (g g' : Gauge d) {W Z : RowSpace d} (pw : purePart W=W) (pz : purePart Z=Z) :
    (∃ e : Perm (Fin (4*2^d)),Conjugates e (rowGroup g W) (rowGroup g' Z)) ↔ Matches W Z := by
  constructor
  · rintro h
    obtain ⟨e,he⟩ := h
    obtain ⟨b,hb⟩ := (coord_conjugacy g g' W Z).mp ⟨e,he⟩
    exact ⟨common_dim_of_conjugacy g g' W Z e he,intrinsic_profile hb⟩
  · intro h
    obtain ⟨e,_,he⟩ := matched_conjugator pw pz h
    exact (coord_conjugacy ..).mpr ⟨e,he⟩

theorem full_point_conjugacy (hd : 3≤d) (g g' : Gauge d) (u u' : BlockOffsets (cubeRule d))
    (z z' : Coordinates d) :
    (∃ e : Perm (Fin (4*2^d)),Conjugates e (((labelledGroups hd g u) z).1) (((labelledGroups hd g' u') z').1)) ↔
      Matches (allRows d z).1 (allRows d z').1 := by
  rw [labelled_group,labelled_group]
  exact conjugacy_iff g g' (allRows d z).2 (allRows d z').2

#print axioms matched_conjugator
#print axioms conjugacy_iff
#print axioms full_point_conjugacy
end
end Erdos722.MotionNormalizer
