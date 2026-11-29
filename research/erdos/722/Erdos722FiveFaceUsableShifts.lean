import Erdos722HalfStepLabellings
import Erdos722FiveFaceFlagCounts

/-! All nonzero differences are usable at admissible five-point orders.
Only free-block sizes one, four and five occur along the marked face. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
noncomputable section

private theorem order_avoids_five_face_sizes {v n l : ℕ} (hv : 5≤v) (ad : v%20=1 ∨ v%20=5)
    (nontrivial : 1<n) (order : n∣v-4) (size : l=1 ∨ l=4 ∨ l=5) : ¬n∣l := by
  intro div
  have bound := Nat.le_of_dvd (show 0<l by omega) div
  have cap : n≤5 := by omega
  interval_cases n <;> omega

theorem five_face_good_shifts {v : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign 2 5)
    {A U : Finset (Fin v)} (ha : A∈D) (sub : U⊆A) (face : U.card=4) (hv : 5≤v)
    (ad : v%20=1 ∨ v%20=5) (d : ZMod (v-U.card)) (nz : d≠0) : GoodShift D U 2 d := by
  have pos : 0<v-U.card := by omega
  let : NeZero (v-U.card) := ⟨pos.ne'⟩
  have divides : addOrderOf d∣v-4 := by
    have ord := addOrderOf_dvd_card (x:=d)
    simpa only [Nat.card_eq_fintype_card,ZMod.card,face] using ord
  have ord : 1<addOrderOf d := by
    have p := addOrderOf_pos d
    have h : addOrderOf d≠1 := fun e => nz (AddMonoid.addOrderOf_eq_one_iff.mp e)
    omega
  refine ⟨ord,?_⟩
  intro B hb _
  apply order_avoids_five_face_sizes hv ad ord divides
  rw [freeBlock_card,design.1 _ hb]
  by_cases eq : B=A
  · subst B
    rw [inter_eq_right.mpr sub,face]
    decide
  · have le := external_face_trace_le_one design ha hb eq sub
    omega

#print axioms five_face_good_shifts
end
end Erdos722.CyclicPacking
