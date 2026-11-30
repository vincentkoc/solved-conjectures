import Erdos478NonzeroReciprocalResultant

/-! The two integer-row polynomials on a joint tuple and their certificate under reduction. -/
namespace Erdos478.ProjectiveErasures
open Polynomial
noncomputable section

def leftRow {R : Type*} [CommRing R] {s n : ℕ} (a : Fin s → ℤ) (z : Fin (s+n) → R) : R[X] :=
  X * numerator a (fun i => z (i.castAdd n))

def rightRow {R : Type*} [CommRing R] {s n : ℕ} (b : Fin n → ℤ) (z : Fin (s+n) → R) : R[X] :=
  numerator b (fun j => z (j.natAdd s))

theorem map_leftRow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {s n : ℕ}
    (a : Fin s → ℤ) (z : Fin (s+n) → R) :
    (leftRow a z).map φ = leftRow a (fun i => φ (z i)) := by
  simp only [leftRow,Polynomial.map_mul,map_X,map_numerator]

theorem map_rightRow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {s n : ℕ}
    (b : Fin n → ℤ) (z : Fin (s+n) → R) :
    (rightRow b z).map φ = rightRow b (fun i => φ (z i)) := map_numerator ..

def CommonParameter {R : Type*} [CommRing R] {s n : ℕ} (a : Fin s → ℤ) (b : Fin n → ℤ)
    (z : Fin (s+n) → R) : Prop := ∃ t : R,(leftRow a z).eval t=0 ∧ (rightRow b z).eval t=0

theorem map_common_parameter {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {s n : ℕ} {a : Fin s → ℤ} {b : Fin n → ℤ} {z : Fin (s+n) → R}
    (h : CommonParameter a b z) : CommonParameter a b (fun i => φ (z i)) := by
  obtain ⟨t,ha,hb⟩ := h
  refine ⟨φ t,?_,?_⟩
  · rw [←map_leftRow,eval_map_apply,ha,map_zero]
  · rw [←map_rightRow,eval_map_apply,hb,map_zero]

theorem map_actual_resultant {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (inj : Function.Injective φ) (f g : R[X]) :
    φ (f.resultant g) = (f.map φ).resultant (g.map φ) := by
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,resultant_map_map]

theorem positive_left_degree {R : Type*} [Field R] [CharZero R] {s n : ℕ}
    (a : Fin s → ℤ) (z : Fin (s+n) → R) (na : a≠0) (inj : Function.Injective z) :
    0<(leftRow a z).natDegree := by
  have hi : Function.Injective (fun i : Fin s => z (i.castAdd n)) :=
    fun _ _ h => Fin.ext (Fin.mk.inj (inj h))
  rw [leftRow,natDegree_mul X_ne_zero (numerator_ne_zero _ _ na hi),natDegree_X]
  omega

#print axioms map_common_parameter
#print axioms map_actual_resultant
#print axioms positive_left_degree
end
end Erdos478.ProjectiveErasures
