import Erdos722FiveFaceGenerator
import Erdos722FiveExactSpectrum

/-! Exact nonvacuous orders for a sharp cyclic orbit fixing four prescribed
block points. The canonical predicate alone also allows orders zero and one. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem five_point_face_orbit_spectrum (v : ℕ) :
    (∃ D : DesignFamily v,D.IsBlockDesign 2 5 ∧ ∃ A∈D,∃ x∈A,MaximumFaceOrbit D (A.erase x) 2 5) ↔
      5≤v ∧ (v%20=1 ∨ v%20=5) := by
  constructor
  · rintro ⟨D,design,A,ha,x,_,_⟩
    have size := design.1 A ha
    have cap : 5≤v := by simpa only [size,Fintype.card_fin] using card_le_univ A
    have h := (Five.Exact.five_spectrum v).mp ⟨D,design⟩
    exact ⟨cap,by omega⟩
  · rintro ⟨cap,ad⟩
    obtain ⟨D,design⟩ := Five.Exact.of_residues ad
    have enough : 2≤(univ : Finset (Fin v)).card := by simpa only [card_univ,Fintype.card_fin] using (show 2≤v by omega)
    obtain ⟨P,_,two⟩ := exists_subset_card_eq enough
    obtain ⟨A,⟨ha,_⟩,_⟩ := design.2 P two
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by rw [design.1 _ ha];decide)
    exact ⟨D,design,A,ha,x,hx,maximum_five_point_face_orbit design ha hx⟩

#print axioms five_point_face_orbit_spectrum
end
end Erdos722.CyclicPacking
