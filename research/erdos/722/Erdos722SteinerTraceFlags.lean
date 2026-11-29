import Erdos722FixedTraceGeometry
import Erdos722FixedTraceCharges
import Erdos722SignedSteinerObstruction

/-! Exact Steiner flag counts bound the image-event incidences at every free point. -/
namespace Erdos722.SubsystemPacking
open Finset
noncomputable section

def incidenceNumber (v t k r : ℕ) : ℕ :=
  (v-r).choose (t-r) / (k-r).choose (t-r)

theorem incidence_eq {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (tk : t≤k) (R : Finset (Fin v)) (rk : R.card≤t) :
    (D.filter (R⊆·)).card=incidenceNumber v t k R.card := by
  have den := Nat.choose_pos (Nat.sub_le_sub_right tk R.card)
  rw [incidenceNumber,←IntegralDesign.flag_count design R rk,Nat.mul_div_cancel_left _ den]

theorem traceFibre_size {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (tk : t≤k) (U R : Finset (Fin v)) (rk : R.card≤t) :
    Fintype.card (traceFibre D U R) ≤ incidenceNumber v t k R.card := by
  rw [Fintype.card_coe,←incidence_eq design tk R rk]
  exact card_le_card fun A h => mem_filter.mpr (fibre_contains h)

def freeSide {X : Type*} [DecidableEq X] (D : Finset (Finset X)) (U R : Finset X)
    (A : traceFibre D U R) := freeBlock U A.val

theorem freeSide_size {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (U R : Finset (Fin v)) (A : traceFibre D U R) :
    (freeSide D U R A).card=k-R.card := by
  obtain ⟨inside,eq⟩ := mem_filter.mp A.property
  rw [freeSide,freeBlock_card,design.1 _ inside,eq]

theorem freeSide_count {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (tk : t≤k) (U R : Finset (Fin v)) (sub : R⊆U) (rk : R.card<t) (x : FreePoints U) :
    pointCount (freeSide D U R) x ≤ incidenceNumber v t k (R.card+1) := by
  classical
  have fresh : x.val∉R := fun hx => x.property (sub hx)
  have size : (insert x.val R).card=R.card+1 := card_insert_of_notMem fresh
  rw [←size,←incidence_eq design tk _ (by omega),pointCount]
  apply card_le_card_of_injOn (fun A : traceFibre D U R => A.val) _ (fun _ _ _ _ eq => Subtype.ext eq)
  intro A h
  obtain ⟨inD,inc⟩ := fibre_contains A.property
  have hx : x.val∈A.val := mem_subtype.mp (mem_filter.mp h).2
  exact mem_filter.mpr ⟨inD,insert_subset hx inc⟩

/-- Total charge bound per existing design and per free point. -/
def incidenceCharge (v u t k : ℕ) : ℝ :=
  ∑ r∈range t,(u.choose r:ℝ) * incidenceNumber v t k (r+1) *
    incidenceNumber v t k r * (((v-u).choose (k-r):ℝ))⁻¹

#print axioms incidence_eq
#print axioms traceFibre_size
#print axioms freeSide_size
#print axioms freeSide_count
end
end Erdos722.SubsystemPacking
