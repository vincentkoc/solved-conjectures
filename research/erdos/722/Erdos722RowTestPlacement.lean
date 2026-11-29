import Erdos722RowPermutationGroups
import Erdos722MixedEditPlacement

/-! # Installing slope tests with a prescribed full point-permutation group -/
namespace Erdos722.ThreeColourRows

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem fill_row_tests {I : Type*} [Fintype I] (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (B : I → Block d) (inj : Function.Injective B) (out : ∀ i, (0 : Cube d)∉(B i).val)
    (q : I → Quasigroup) (W : RowSpace d)
    (test : ∀ v : Datum d,(∀ i,Period (q i) (restriction (B i) v)) ↔ Annihilates v W) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤Fintype.card I ∧
      automorphisms (design d hd b)=rowGroup g W := by
  classical
  let S := univ.image B
  let Q := Function.extend B q (cosets g u)
  have atB (i : I) : Q (B i)=q i := inj.extend_apply ..
  let b := EditSpectrum.interpolate g u S Q
  have off (D : Block d) (h : D∈S) : (0 : Cube d)∉D.val := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact out i
  have keep := interpolated_motions (hd:=hd) g u S 0 off Q
  have trace (v : Datum d) : field g v∈motionGroup hd b ↔ Annihilates v W := by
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
    exact (mem_rowGroup ..).mpr ((trace v).mp mt)
  · rintro ⟨v,h,rfl⟩
    exact (labelledShift_mem ..).mpr ((trace v).mpr ((readRows_kernel ..).mp h))

theorem assemble_rows {I J : Type*} [Fintype I] [Fintype J]
    (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (W : RowSpace d)
    (fixed : I → Block d) (inj : Function.Injective fixed) (out : ∀ i,0∉(fixed i).val)
    (q : I → Quasigroup) (F : J → FreeRequest d) (budget : Fintype.card I+Fintype.card J≤d)
    (test : ∀ v, ((∀ i,Period (q i) (restriction (fixed i) v)) ∧ (∀ j,(F j).test v)) ↔ Annihilates v W) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤Fintype.card I+Fintype.card J ∧
        automorphisms (design d hd b)=rowGroup g W := by
  obtain ⟨B,ib,safe⟩ := residual_placement hd fixed F budget
  choose q' hit using (fun j => (F j).table (B j) (safe j).2.1)
  let place : I ⊕ J → Block d := Sum.elim fixed B
  have ip : Function.Injective place := by
    rintro (i|j) (k|l) eq
    · exact congrArg Sum.inl (inj eq)
    · exact ((safe l).2.2 i eq.symm).elim
    · exact ((safe j).2.2 k eq).elim
    · exact congrArg Sum.inr (ib eq)
  have free : ∀ i,0∉(place i).val := by
    rintro (i|j)
    · exact out i
    · exact (safe j).1
  have trace (v : Datum d) : (∀ i, Period (Sum.elim q q' i) (restriction (place i) v)) ↔ Annihilates v W := by
    rw [←test,Sum.forall]
    simp only [place,Sum.elim_inl,Sum.elim_inr,hit]
  simpa only [Fintype.card_sum] using fill_row_tests hd g u place ip free (Sum.elim q q') W trace

#print axioms fill_row_tests
#print axioms assemble_rows
end
end Erdos722.ThreeColourRows
