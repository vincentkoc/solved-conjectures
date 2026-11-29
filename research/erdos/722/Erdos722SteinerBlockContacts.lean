import Erdos722ForcedOverlapChanges
import Erdos722SignedSteinerObstruction

/-! Uniform bounds for the blocks meeting an exposed set of points in a canonical Steiner system. -/
namespace Erdos722.PoissonOverlap
open Finset
noncomputable section

def pointLoad {X : Type*} [DecidableEq X] (D : Finset (Finset X)) (x : X) :=
  (D.filter fun A => x∈A).card

theorem point_load_eq {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t k) (ht : 1≤t) (tk : t≤k) (x y : Fin v) :
    pointLoad D x=pointLoad D y := by
  have row (z : Fin v) : (k-1).choose (t-1)*pointLoad D z=(v-1).choose (t-1) := by
    simpa [pointLoad] using IntegralDesign.flag_count d {z} (by simpa using ht)
  exact Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (by omega)) ((row x).trans (row y).symm)

theorem contact_bound {X : Type*} [DecidableEq X] (D : Finset (Finset X)) (H : Finset X) :
    (touching H D).card ≤ ∑ x∈H,pointLoad D x := by
  have sub : touching H D ⊆ H.biUnion (fun x => D.filter fun A => x∈A) := by
    intro A h
    obtain ⟨hA,meets⟩ := mem_filter.mp h
    obtain ⟨x,hx,hH⟩ := not_disjoint_iff.mp meets
    exact mem_biUnion.mpr ⟨x,hH,mem_filter.mpr ⟨hA,hx⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le ..)

theorem point_load_total {X : Type*} [Fintype X] [DecidableEq X] (D : Finset (Finset X))
    {k : ℕ} (size : ∀ A∈D,A.card=k) : ∑ x : X,pointLoad D x=k*D.card := by
  simp only [pointLoad,card_filter]
  rw [sum_comm]
  calc _ = ∑ _A∈D,k := by
         apply sum_congr rfl
         intro A hA
         rw [←card_filter]
         simpa using size A hA
       _ = _ := by simp [mul_comm]

theorem canonical_contact_bound {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t k) (ht : 1≤t) (tk : t≤k) (H : Finset (Fin v)) :
    v*(touching H D).card ≤ H.card*k*D.card := by
  by_cases hv : 0<v
  · let x : Fin v := ⟨0,hv⟩
    have reg (y : Fin v) : pointLoad D y=pointLoad D x := point_load_eq d ht tk y x
    have tot := point_load_total D d.1
    simp only [reg,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] at tot
    have bd := contact_bound D H
    simp only [reg,sum_const,nsmul_eq_mul,Nat.cast_id] at bd
    calc _ ≤ v*(H.card*pointLoad D x) := Nat.mul_le_mul_left v bd
         _ = H.card*(v*pointLoad D x) := by ac_rfl
         _ = _ := by rw [tot]; ac_rfl
  · have : v=0 := by omega
    simp [this]

#print axioms pointLoad
#print axioms point_load_eq
#print axioms contact_bound
#print axioms point_load_total
#print axioms canonical_contact_bound
end
end Erdos722.PoissonOverlap
