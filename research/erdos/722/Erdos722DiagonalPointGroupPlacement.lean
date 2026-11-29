import Erdos722TwoColourSlopeIndex
import Erdos722AvailableAffineEdits

/-! # Simultaneous local cuts on distinct blocks away from the origin -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- If each request has at least as many candidate blocks as there are requests, Hall gives
a placement. All chosen blocks avoid the same base point. -/
theorem place_directions {I : Type*} [Fintype I] (hd : 3≤d) (x : I → Cube d)
    (nz : ∀ i,x i≠0) (budget : Fintype.card I≤d) :
    ∃ b : I → Block d, Function.Injective b ∧ ∀ i, 0∉(b i).val ∧ x i∈directionsOf (b i) := by
  let t (i : I) := available (x i)
  have hall (s : Finset I) : s.card≤(s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    · exact (card_le_univ s).trans (budget.trans ((available_card hd (nz i)).trans
        (card_le_card (subset_biUnion_of_mem t hi))))
  obtain ⟨b,inj,mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨b,inj,fun i => (mem_filter.mp (mem i)).2⟩

theorem fill_tests {I : Type*} [Fintype I] (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (B : I → Block d) (inj : Function.Injective B) (out : ∀ i, (0 : Cube d)∉(B i).val)
    (q : I → Quasigroup) (c e : Fibre) (U V : Submodule (ZMod 2) (Cube d))
    (test : ∀ v : Datum d,(∀ i,Period (q i) (restriction (B i) v)) ↔ Flat c U v ∧ Flat e V v) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤Fintype.card I ∧
      automorphisms (design d hd b)=slopeGroup g c U ⊓ slopeGroup g e V := by
  classical
  let S := univ.image B
  let Q := Function.extend B q (cosets g u)
  have atB (i : I) : Q (B i)=q i := inj.extend_apply ..
  let b := EditSpectrum.interpolate g u S Q
  have off (D : Block d) (h : D∈S) : (0 : Cube d)∉D.val := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact out i
  have keep := interpolated_motions (hd:=hd) g u S 0 off Q
  have trace (v : Datum d) : field g v∈motionGroup hd b ↔ Flat c U v ∧ Flat e V v := by
    have center := (field_range g u hd _).mpr ⟨v,rfl⟩
    rw [show field g v∈motionGroup hd b ↔ _ from keep _,and_iff_right center,←test]
    have cut (i : I) := fixed_period (read_sum_zero center (B i)) (q i)
    constructor
    · intro h i
      have measured := h (B i) (mem_image_of_mem B (mem_univ i))
      rw [atB] at measured
      simpa only [read_field] using (cut i).mp measured
    · intro h D hD
      obtain ⟨i,_,rfl⟩ := mem_image.mp hD
      rw [atB]
      exact (cut i).mpr (by simpa only [read_field] using h i)
  refine ⟨b,(card_le_card (changed_interpolate ..)).trans (by simp [S,card_image_of_injective _ inj]),?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := all_labelled_shifts hd b h
    have mt := (labelledShift_mem ..).mp h
    obtain ⟨v,rfl⟩ := (field_range g u hd t).mp ((keep t).mp mt).1
    exact ⟨(field_mem_slope ..).mpr ((trace v).mp mt).1,(field_mem_slope ..).mpr ((trace v).mp mt).2⟩
  · rintro ⟨⟨v,_,rfl⟩,other⟩
    apply (labelledShift_mem ..).mpr
    exact (trace v).mpr ⟨‹Flat c U v›,(field_mem_slope ..).mp other⟩

#print axioms place_directions
#print axioms fill_tests
end
end Erdos722.DiagonalPeriods
