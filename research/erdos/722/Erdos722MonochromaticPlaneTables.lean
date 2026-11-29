import Erdos722EditedBlockDirections
import Erdos722ExactLocalPlanePeriods

/-! # A Latin table imposing a single binary colour throughout a base plane -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance PlaneSpectrum
open scoped Classical
noncomputable section

def contrasts (c : Fibre) : Word →+ Fibre where
  toFun x := (dot c (x 1)-dot c (x 0),dot c (x 2)-dot c (x 0))
  map_zero' := by simp [dot]
  map_add' x y := by
    apply Prod.ext <;> simp [dot,mul_add] <;> abel

theorem contrasts_zero (c : Fibre) (x : Word) :
    contrasts c x=0 ↔ ∀ i,dot c (x i)=dot c (x 0) := by
  change (_,_)=(0,0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨a,b⟩ i
    fin_cases i
    · rfl
    · exact a
    · exact b
  · exact fun h => ⟨h 1,h 2⟩

theorem plane_table {c : Fibre} (hc : c≠0) :
    ∃ q : Quasigroup,∀ x,Period q x ↔ ∀ i,dot c (x i)=dot c (x 0) := by
  have onto := (show ∀ c : Fibre,c≠0 → Function.Surjective (contrasts c) by decide +kernel) c hc
  have blind := (show ∀ c : Fibre,c≠0 → ∃ w : Fibre,w≠0 ∧ ∀ j : Fin 3,contrasts c (Pi.single j w)=0 by decide +kernel) c hc
  obtain ⟨q,hq⟩ := (local_cut_iff (contrasts c) onto).mpr (Or.inr blind)
  exact ⟨q,fun x => (hq x).trans (contrasts_zero c x)⟩

#print axioms plane_table
end
end Erdos722.SlopeEdits
