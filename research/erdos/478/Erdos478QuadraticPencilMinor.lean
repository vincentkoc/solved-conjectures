import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Two additive relations eliminate both finite-field coefficients of a quadratic pencil. -/
namespace Erdos478.QuadraticPencils
open Finset
noncomputable section

def moment {R : Type*} [CommRing R] {s : ℕ} (j : ℕ) (a : Fin s → ℤ) (x : Fin s → R) : R :=
  ∑ i,(a i : R)*(x i)^j

def pencilMinor {R : Type*} [CommRing R] {s t : ℕ} (a : Fin s → ℤ) (b : Fin t → ℤ)
    (x : Fin s → R) (y : Fin t → R) : R := moment 2 a x * moment 1 b y - moment 1 a x * moment 2 b y

theorem map_moment {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ}
    (j : ℕ) (a : Fin s → ℤ) (x : Fin s → R) : f (moment j a x)=moment j a (fun i => f (x i)) := by
  simp [moment]

theorem map_pencil_minor {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s t : ℕ}
    (a : Fin s → ℤ) (b : Fin t → ℤ) (x : Fin s → R) (y : Fin t → R) :
    f (pencilMinor a b x y)=pencilMinor a b (fun i => f (x i)) (fun j => f (y j)) := by
  simp only [pencilMinor,map_sub,map_mul,map_moment]

theorem pencil_sum {R : Type*} [CommRing R] {s : ℕ} (u v : R) (a : Fin s → ℤ) (x : Fin s → R) :
    (∑ i,(a i : R)*(u*(x i)^2+v*x i))=u*moment 2 a x+v*moment 1 a x := by
  simp only [moment,pow_one,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem minor_of_relations {F : Type*} [Field F] {s t : ℕ} {u v : F} (nonconstant : u≠0 ∨ v≠0)
    (a : Fin s → ℤ) (b : Fin t → ℤ) (x : Fin s → F) (y : Fin t → F)
    (left : ∑ i,(a i : F)*(u*(x i)^2+v*x i)=0)
    (right : ∑ i,(b i : F)*(u*(y i)^2+v*y i)=0) : pencilMinor a b x y=0 := by
  rw [pencil_sum] at left right
  rcases nonconstant with nu|nv
  · apply (mul_eq_zero.mp (show u*pencilMinor a b x y=0 by
      unfold pencilMinor
      linear_combination moment 1 b y * left - moment 1 a x * right)).resolve_left nu
  · apply (mul_eq_zero.mp (show v*pencilMinor a b x y=0 by
      unfold pencilMinor
      linear_combination moment 2 a x * right - moment 2 b y * left)).resolve_left nv

#print axioms map_moment
#print axioms map_pencil_minor
#print axioms pencil_sum
#print axioms minor_of_relations
end
end Erdos478.QuadraticPencils
