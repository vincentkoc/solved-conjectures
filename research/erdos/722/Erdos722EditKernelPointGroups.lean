import Erdos722SteinerExactPlaneSpectrum

/-! # Editing selected Latin tables with an exterior anchor gives the full prescribed point group -/
namespace Erdos722.EditRadius
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem edit_kernel_group (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (S : Finset (Block d))
    (o : Cube d) (free : ∀ B∈S,o∉B.val) (q : Block d → Quasigroup) (L : Datum d →+ Fibre)
    (cut : ∀ v,(∀ B∈S,Period (q B) (restriction B v)) ↔ L v=0) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤S.card ∧ automorphisms (design d hd b)=jointCut g L := by
  let b := EditSpectrum.interpolate g u S q
  have keep := interpolated_motions (hd:=hd) g u S o free q
  have trace (v : Datum d) : field g v∈motionGroup hd b ↔ L v=0 := by
    have inside := (field_range g u hd _).mpr ⟨v,rfl⟩
    rw [show field g v∈motionGroup hd b ↔ _ from keep _,and_iff_right inside,←cut]
    apply forall_congr'
    intro B
    exact forall_congr' fun _ => (fixed_period (read_sum_zero inside B) _).trans (by rw [read_field])
  refine ⟨b,card_le_card (changed_interpolate ..),?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := all_labelled_shifts hd b h
    have mt := (labelledShift_mem ..).mp h
    obtain ⟨v,rfl⟩ := (field_range g u hd t).mp ((keep t).mp mt).1
    exact ⟨v,(trace v).mp mt,rfl⟩
  · rintro ⟨v,z,rfl⟩
    exact (labelledShift_mem ..).mpr ((trace v).mpr z)

theorem one_table (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d)
    (P : Word →+ Fibre) (onto : Function.Surjective P) (ok : LocalCut P) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤1 ∧
      automorphisms (design d hd b)=jointCut g (P.comp (restriction B)) := by
  obtain ⟨o,off⟩ := exterior hd B
  obtain ⟨q,cut⟩ := (local_cut_iff P onto).mpr ok
  simpa only [card_singleton] using edit_kernel_group hd g u {B} o (by simpa only [mem_singleton,forall_eq] using off)
    (fun _ => q) (P.comp (restriction B)) (fun v => by simpa only [mem_singleton,forall_eq,AddMonoidHom.comp_apply] using cut (restriction B v))

#print axioms edit_kernel_group
#print axioms one_table
end
end Erdos722.EditRadius
