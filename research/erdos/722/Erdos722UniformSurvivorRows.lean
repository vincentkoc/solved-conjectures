import Erdos722ThreeColourSlopePairing
import Erdos722TableSlopeTests
import Erdos722DisjointSlopeEditLower

/-! # The unique row space read by all changed tables that preserve uniform translations -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def TableTest.entries : TableTest d → List (Fibre × Cube d)
  | .free => []
  | .scalar c x => [(c,x)]
  | .plane c x y => [(c,x),(c,y)]
  | .vector x => [((1,0),x),((0,1),x)]

theorem TableTest.pass_entries (t : TableTest d) (v : Datum d) :
    t.Pass v ↔ ∀ e∈t.entries,rowForm v (colourRow e.1 e.2)=0 := by
  cases t <;> simp [TableTest.Pass,TableTest.entries,rowForm_colour]

def testRows {I : Type*} (t : I → TableTest d) : RowSpace d :=
  Submodule.span (ZMod 2) {p | ∃ i e, e∈(t i).entries ∧ colourRow e.1 e.2=p}

theorem pass_testRows {I : Type*} (t : I → TableTest d) (v : Datum d) :
    (∀ i,(t i).Pass v) ↔ Annihilates v (testRows t) := by
  change _ ↔ Submodule.span _ _ ≤ _
  rw [Submodule.span_le]
  constructor
  · rintro h _ ⟨i,e,he,rfl⟩
    exact ((t i).pass_entries v).mp (h i) e he
  · intro h i
    exact ((t i).pass_entries v).mpr fun e he => h ⟨i,e,he,rfl⟩

theorem colourRow_pure (W : RowSpace d) {c : Fibre} {x : Cube d} (h : colourRow c x∈W) :
    colourRow c x∈purePart W := by
  obtain ⟨one,two,both⟩ := (rows_le_iff (firstSpace W) (secondSpace W) (diagonalSpace W) (purePart W)).mp le_rfl
  rcases (show ∀ c : Fibre,c=(0,0) ∨ c=(1,0) ∨ c=(0,1) ∨ c=(1,1) by decide) c with rfl|rfl|rfl|rfl
  · simp only [colourRow,zero_smul];exact (purePart W).zero_mem
  · simp only [colourRow,one_smul,zero_smul] at h ⊢
    exact one h
  · simp only [colourRow,one_smul,zero_smul] at h ⊢
    exact two h
  · simp only [colourRow,one_smul] at h ⊢
    exact both h

theorem testRows_pure {I : Type*} (t : I → TableTest d) : purePart (testRows t)=testRows t := by
  apply le_antisymm (purePart_le _)
  apply Submodule.span_le.mpr
  rintro p ⟨i,e,he,rfl⟩
  exact colourRow_pure _ (Submodule.subset_span ⟨i,e,he,rfl⟩)

theorem extract_tests (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (constants : ∀ w : Fibre,(fun _ => w)∈survivors hd g b) :
    ∃ t : ↥(changed (cosets g u) b) → TableTest d,∀ v,v∈survivors hd g b ↔ Annihilates v (testRows t) := by
  let S := changed (cosets g u) b
  let q (B : Block d) := gaugePull g B (b B)
  have diag (B : S) : Diagonal (q B).val := (diagonal_iff _).mpr fun w => by
    have h := (changed_trace hd g u b _).mp (constants w) B B.prop
    simpa only [constant_restrict] using h
  choose t ht using fun B : S => local_test B.val (q B) (diag B)
  have trace (v : Datum d) : v∈survivors hd g b ↔ Annihilates v (testRows t) := by
    rw [←pass_testRows,changed_trace hd g u b]
    exact ⟨fun h B => (ht B v).mp (h B B.prop),fun h B hb => (ht ⟨B,hb⟩ v).mpr (h ⟨B,hb⟩)⟩
  exact ⟨t,trace⟩

theorem survivor_rows (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (constants : ∀ w : Fibre,(fun _ => w)∈survivors hd g b) :
    ∃! W : RowSpace d,purePart W=W ∧ ∀ v,v∈survivors hd g b ↔ Annihilates v W := by
  obtain ⟨t,trace⟩ := extract_tests hd g u b constants
  exact ⟨testRows t,⟨testRows_pure t,trace⟩,fun W h => annihilator_injective fun v => (h.2 v).symm.trans (trace v)⟩

#print axioms pass_testRows
#print axioms testRows_pure
#print axioms survivor_rows
end
end Erdos722.ThreeColourRows
