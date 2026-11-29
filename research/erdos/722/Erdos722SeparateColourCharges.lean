import Erdos722CanonicalSlopeAxes

/-! # Charging local tests to individual colours when the common direction space vanishes -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
open scoped Classical
noncomputable section
variable {d : ℕ} {I : Type*} [Fintype I]

def TableTest.scalarData : TableTest d → Fibre × Finset (Cube d)
  | .free | .vector _ => (0,∅)
  | .scalar c x => (c,{x})
  | .plane c x y => (c,{x,y})

def TableTest.vectorAxis : TableTest d → Cube d
  | .vector x => x
  | _ => 0

omit [Fintype I] in
theorem vectorAxis_common (t : I → TableTest d) (b : I) : (t b).vectorAxis∈common (testRows t) := by
  cases e : t b with
  | vector x =>
    have row (c : Fibre) (h : (c,x)∈(TableTest.vector x).entries) : colourRow c x∈testRows t :=
      Submodule.subset_span ⟨b,(c,x),e ▸ h,rfl⟩
    constructor
    · change (x,0)∈testRows t
      simpa only [colourRow,one_smul,zero_smul] using row (1,0) (by simp [TableTest.entries])
    · change (0,x)∈testRows t
      simpa only [colourRow,one_smul,zero_smul] using row (0,1) (by simp [TableTest.entries])
  | _ => exact (common (testRows t)).zero_mem

theorem pass_scalarData (a : TableTest d) (v : Datum d) (zero : a.vectorAxis=0) :
    a.Pass v ↔ ∀ x∈a.scalarData.2,slope a.scalarData.1 v x=0 := by
  cases a with
  | vector x => change x=0 at zero; simp [TableTest.Pass,TableTest.scalarData,zero]
  | _ => simp [TableTest.Pass,TableTest.scalarData]

def charges (t : I → TableTest d) (i : Fin 3) : Finset I := univ.filter fun b => (t b).scalarData.1=primary i
def chargedAxes (t : I → TableTest d) (i : Fin 3) := (charges t i).biUnion fun b => (t b).scalarData.2
def scalarSpace (t : I → TableTest d) (i : Fin 3) : AxisSpace d :=
  Submodule.span (ZMod 2) ((chargedAxes t i : Finset _) : Set (Cube d))

theorem scalarSpace_flat (t : I → TableTest d) (i : Fin 3) (v : Datum d) :
    Flat (primary i) (scalarSpace t i) v ↔ ∀ b,(t b).scalarData.1=primary i →
      ∀ x∈(t b).scalarData.2,slope (primary i) v x=0 := by
  rw [flat_iff,scalarSpace,Submodule.span_le]
  constructor
  · intro h b eq x hx
    exact h (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,eq⟩,hx⟩)
  · intro h x hx
    obtain ⟨b,hb,inside⟩ := mem_biUnion.mp hx
    exact h b (mem_filter.mp hb).2 x inside

theorem separated_tests (t : I → TableTest d) (zero : common (testRows t)=⊥) (v : Datum d) :
    (∀ b,(t b).Pass v) ↔ ∀ i,Flat (primary i) (scalarSpace t i) v := by
  have noVector (b) : (t b).vectorAxis=0 := by
    have h := vectorAxis_common t b
    rwa [zero,Submodule.mem_bot] at h
  constructor
  · intro h i
    apply (scalarSpace_flat ..).mpr
    intro b eq x hx
    exact eq ▸ (pass_scalarData _ _ (noVector b)).mp (h b) x hx
  · intro h b
    apply (pass_scalarData _ _ (noVector b)).mpr
    by_cases z : (t b).scalarData.1=0
    · intro x _
      simp [z,slope,dot]
    obtain ⟨i,eq⟩ := (show ∀ c : Fibre,c≠0 → ∃ i : Fin 3,c=primary i by decide +kernel) _ z
    rw [eq]
    exact (scalarSpace_flat ..).mp (h i) b eq

theorem scalar_budget_of_charge (t : I → TableTest d) (i : Fin 3) :
    (dim (scalarSpace t i)+1)/2≤(charges t i).card := by
  have localSize (a : TableTest d) : a.scalarData.2.card≤2 := by
    cases a with
    | plane c x y => exact (card_insert_le x {y}).trans (by simp)
    | _ => simp [TableTest.scalarData]
  have size : (chargedAxes t i).card≤2*(charges t i).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _b∈charges t i,2 := sum_le_sum fun b _ => localSize (t b)
      _ = _ := by simp [Nat.mul_comm]
  have rank := finrank_span_finset_le_card (R:=ZMod 2) (chargedAxes t i)
  change dim (scalarSpace t i)≤_ at rank
  omega

#print axioms vectorAxis_common
#print axioms separated_tests
#print axioms scalar_budget_of_charge
end
end Erdos722.ThreeColourRows
