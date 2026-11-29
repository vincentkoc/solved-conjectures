import Erdos722CanonicalSlopeAxes

/-! # Sharing a single common line between two of the three scalar covers -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
variable {d : ℕ}

theorem flat_vectors (A : AxisSpace d) (v : Datum d) :
    (∀ i,Flat (primary i) A v) ↔ ∀ x∈A,VectorPass v x := by
  constructor
  · intro h x hx
    exact (both_bits (c:=(1,0)) (e:=(0,1)) (by decide) (by decide) (by decide) v x).mpr
      ⟨(flat_iff ..).mp (h 0) hx,(flat_iff ..).mp (h 1) hx⟩
  · intro h i
    apply (flat_iff ..).mpr
    intro x hx
    change slope (primary i) v x=0
    rw [←colour_delta,h x hx]
    simp [dot]

def augmented (W : RowSpace d) (D L : AxisSpace d) (skip : Fin 3) (i : Fin 3) : AxisSpace d :=
  (D⊓axes W i)⊔(if i=skip then ⊥ else L)

theorem augmented_rank {W : RowSpace d} {D L : AxisSpace d} (comp : IsCompl (common W) D)
    (le : L≤common W) (skip i : Fin 3) :
    dim (augmented W D L skip i)=dim (D⊓axes W i)+(if i=skip then 0 else dim L) := by
  by_cases h : i=skip
  · simp [augmented,h]
  · simp only [augmented,h,if_false]
    have dis : Disjoint (D⊓axes W i) L := comp.symm.disjoint.mono inf_le_left le
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (D⊓axes W i) L
    rwa [dis.eq_bot,finrank_bot,add_zero] at eq

theorem augmented_apart {W : RowSpace d} {D L : AxisSpace d} (comp : IsCompl (common W) D)
    (le : L≤common W) (skip : Fin 3) (i j : Fin 3) (ne : i≠j) :
    dim (augmented W D L skip i⊓augmented W D L skip j)≤dim L := by
  have sub (i) : (if i=skip then ⊥ else L)≤L := by split <;> simp
  have bounded (i) : augmented W D L skip i≤axes W i := sup_le inf_le_right ((sub i).trans (le.trans (common_le W i)))
  apply Submodule.finrank_mono
  apply sliced_intersection comp le ne (bounded i) (bounded j)
  exact sup_le (inf_le_left.trans le_sup_right) ((sub i).trans le_sup_left)

theorem augmented_trace {W : RowSpace d} (pure : purePart W=W) {D L K : AxisSpace d}
    (comp : IsCompl (common W) D) (splitK : L⊔K=common W) (skip : Fin 3) (v : Datum d) :
    ((∀ i,Flat (primary i) (augmented W D L skip i) v) ∧ ∀ x∈K,VectorPass v x) ↔ Annihilates v W := by
  have two : ∀ (s : Fin 3) (w : Fibre),(∀ i,i≠s → dot (primary i) w=0) → w=0 := by decide +kernel
  have leL : L≤common W := splitK ▸ le_sup_left
  have leK : K≤common W := splitK ▸ le_sup_right
  rw [←flat_axes pure,←flat_vectors]
  have incl (i : Fin 3) {A B : AxisSpace d} (h : A≤B) (f : Flat (primary i) B v) : Flat (primary i) A v :=
    (flat_iff ..).mpr (h.trans ((flat_iff ..).mp f))
  constructor
  · rintro ⟨scalar,shared⟩
    have a (i) := (flat_sup ..).mp (scalar i)
    have line : ∀ x∈L,VectorPass v x := by
      intro x hx
      apply two skip
      intro i ne
      rw [colour_delta]
      have pass := (a i).2
      rw [if_neg ne] at pass
      exact (flat_iff ..).mp pass hx
    have both := (flat_vectors L v).mpr line
    intro i
    rw [←slice_sup (common_le W i) comp,flat_sup,←splitK,flat_sup]
    exact ⟨⟨both i,shared i⟩,(a i).1⟩
  · intro f
    refine ⟨fun i => ?_,fun i => incl i (leK.trans (common_le W i)) (f i)⟩
    apply incl i _ (f i)
    apply sup_le inf_le_right
    split
    · exact bot_le
    · exact leL.trans (common_le W i)

#print axioms augmented_rank
#print axioms augmented_apart
#print axioms augmented_trace
end
end Erdos722.ThreeColourRows
