import Erdos722AffinePlaneColourConditions
import Erdos722DirectionBasisPlanes

/-! # Realizing a subspace of directions as the full point group of a Steiner filling -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem fill_cover (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c : Fibre} (hc : c≠0) {U : Submodule (ZMod 2) (Cube d)} {T : Finset (Cube d)} {S : Finset (Block d)}
    (span : Submodule.span (ZMod 2) (T : Set (Cube d))=U) (ok : Covers U T S)
    {o : Cube d} (free : ∀ B∈S,o∉B.val) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤S.card ∧
      automorphisms (design d hd b)=slopeGroup g c U := by
  obtain ⟨q,table⟩ := plane_table hc
  let b := EditSpectrum.interpolate g u S (fun _ => q)
  have keep := interpolated_motions (hd:=hd) g u S o free (fun _ => q)
  have trace (v : Datum d) : field g v∈motionGroup hd b ↔ Flat c U v := by
    have center := (field_range g u hd _).mpr ⟨v,rfl⟩
    rw [show field g v∈motionGroup hd b ↔ _ from keep _,and_iff_right center,flat_iff]
    have local_test (B : Block d) (hb : B∈S) :
        fixedBy (readBlock g B (field g v)) q ↔ ∀ x∈B.val,x∈(slope c v).ker :=
      (fixed_period (read_sum_zero center B) _).trans (by rw [read_field,table,block_colours hd g u B c v (ok.1 B hb).1])
    constructor
    · intro h
      rw [←span,Submodule.span_le]
      intro x hx
      obtain ⟨B,bS,bx⟩ := ok.2 x hx
      exact (local_test B bS).mp (h B bS) x bx
    · exact fun h B hb => (local_test B hb).mpr (fun x hx => h ((ok.1 B hb).2 x hx))
  refine ⟨b,card_le_card (changed_interpolate ..),?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := all_labelled_shifts hd b h
    have mt := (labelledShift_mem ..).mp h
    obtain ⟨v,rfl⟩ := (field_range g u hd t).mp ((keep t).mp mt).1
    exact ⟨v,(trace v).mp mt,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact (labelledShift_mem ..).mpr ((trace v).mpr h)

theorem rank_ge_two_edit (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {c : Fibre} (hc : c≠0) (U : Submodule (ZMod 2) (Cube d)) (hr : 2≤Module.finrank (ZMod 2) U) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card≤(Module.finrank (ZMod 2) U+1)/2 ∧
      automorphisms (design d hd b)=slopeGroup g c U := by
  obtain ⟨T,S,span,ok,cap⟩ := basis_plane_cover U hr
  have rd : Module.finrank (ZMod 2) U≤d := by simpa [Cube] using U.finrank_le
  obtain ⟨o,free⟩ := exterior_budget S (fun B hb => (ok.1 B hb).1) hd (by omega)
  obtain ⟨b,small,grp⟩ := fill_cover hd g u hc span ok free
  exact ⟨b,small.trans cap,grp⟩

#print axioms fill_cover
#print axioms rank_ge_two_edit
end
end Erdos722.SlopeEdits
