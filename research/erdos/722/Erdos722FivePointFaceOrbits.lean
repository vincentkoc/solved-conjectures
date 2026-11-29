import Erdos722FiveFaceFiniteBudget
import Erdos722FiveFaceUsableShifts
import Erdos722SharpOrbitFromLabelling

/-! A cycle fixing any four-point face of any five-point Steiner pair design
has the maximum possible number of mutually block-disjoint copies. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

private theorem singleton_free_face {v : ℕ} (D : DesignFamily v) (U : Finset (Fin v))
    (size : v-U.card=1) : ∃ e : FreePoints U ≃ ZMod (v-U.card),Safe D U 2 e := by
  let : NeZero (v-U.card) := ⟨by omega⟩
  let e : FreePoints U ≃ ZMod (v-U.card) := Fintype.equivOfCardEq (by simp)
  refine ⟨e,?_⟩
  intro d hd
  have lim := ZMod.val_lt d
  have zero : d=0 := (ZMod.val_eq_zero _).mp (by omega)
  have h := hd.1
  rw [zero,addOrderOf_zero] at h
  omega

theorem maximum_five_point_face_orbit {v : ℕ} {D : DesignFamily v} (design : D.IsBlockDesign 2 5)
    {A : Finset (Fin v)} (ha : A∈D) {x : Fin v} (hx : x∈A) :
    MaximumFaceOrbit D (A.erase x) 2 5 := by
  let U := A.erase x
  have ak := design.1 A ha
  have cap : 5≤v := by simpa only [ak,Fintype.card_fin] using card_le_univ A
  have sub : U⊆A := erase_subset _ _
  have face : U.card=4 := by dsimp [U];rw [card_erase_of_mem hx,ak]
  have flag := IntegralDesign.flag_count design ({x} : Finset (Fin v)) (by simp)
  have four : 4*(D.filter ({x}⊆·)).card=v-1 := by simpa using flag
  have five : 5∣v*(v-1) := ⟨4*D.card,by rw [←five_total_block_count design];ring⟩
  have ad : v%20=1 ∨ v%20=5 := by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp five with m|m <;> omega
  have good := five_face_good_shifts design ha sub face cap ad
  have safe : ∃ e : FreePoints U ≃ ZMod (v-U.card),Safe D U 2 e := by
    by_cases trivial : v=5
    · exact singleton_free_face D U (by omega)
    · have large : 21≤v := by omega
      exact half_step_labelling design (by decide) U (by omega) (by omega) good
        (five_face_budget design ha sub face large)
  obtain ⟨e,he⟩ := safe
  exact maximum_orbit_from_face_labelling design ha hx e he good

#print axioms maximum_five_point_face_orbit
end
end Erdos722.CyclicPacking
