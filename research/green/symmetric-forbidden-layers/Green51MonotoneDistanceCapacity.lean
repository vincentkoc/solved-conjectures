import Green51EvenLayerCapacity

/-! # The even-dimensional forbidden-layer capacities increase with distance -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped BigOperators

theorem ball_succ (n i : ℕ) : ballSum n (i+1) = ballSum n i + n.choose i := by
  simp [ballSum,totalWeight,sum_range_succ]

theorem ball_mono (n : ℕ) : Monotone (ballSum n) :=
  monotone_nat_of_le_succ fun i => by rw [ball_succ]; omega

theorem triple_step {n i : ℕ} (room : 4*(i+1) ≤ n+1) : 3*n.choose i ≤ n.choose (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  calc
    (3*n.choose i)*(i+1) = n.choose i*(3*(i+1)) := by ring
    _ ≤ n.choose i*(n-i) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (Nat.choose_succ_right_eq n i).symm

theorem three_layers {n i f g : ℕ} (close : f ≤ g+3) (low : f ≤ i) (cap : i ≤ n/2)
    (room : 4*f ≤ n+1) : ballSum n f ≤ ballSum n g + n.choose i := by
  by_cases before : f ≤ g
  · exact (ball_mono n before).trans (Nat.le_add_right _ _)
  · have lift := binomial_monotone n f i low cap
    have cases : f = g+1 ∨ f = g+2 ∨ f = g+3 := by omega
    rcases cases with rfl|rfl|rfl
    · have last := triple_step (n:=n) (i:=g) room
      rw [ball_succ]; omega
    · have last : 3*n.choose (g+1) ≤ n.choose (g+2) := triple_step (n:=n) (i:=g+1) room
      have first := binomial_monotone n g (g+1) (by omega) (by omega)
      rw [ball_succ,ball_succ]; omega
    · have last : 3*n.choose (g+2) ≤ n.choose (g+3) := triple_step (n:=n) (i:=g+2) room
      have one := binomial_monotone n g (g+2) (by omega) (by omega)
      have two := binomial_monotone n (g+1) (g+2) (by omega) (by omega)
      rw [ball_succ,ball_succ,ball_succ]; omega

def evenCapacity (n s : ℕ) := ballSum n s + ballSum n (min s (n+1-3*s))

theorem capacity_step {n s : ℕ} (cap : s ≤ n/2) : evenCapacity n s ≤ evenCapacity n (s+1) := by
  let f := min s (n+1-3*s)
  let g := min (s+1) (n+1-3*(s+1))
  have h := three_layers (n:=n) (i:=s) (f:=f) (g:=g) (by dsimp [f,g]; omega)
    (min_le_left ..) cap (by dsimp [f]; omega)
  change ballSum n s + ballSum n f ≤ ballSum n (s+1) + ballSum n g
  rw [ball_succ]
  omega

theorem capacity_mono {n s t : ℕ} (st : s ≤ t) (cap : t ≤ n/2) :
    evenCapacity n s ≤ evenCapacity n t := by
  induction st with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (capacity_step (by omega))

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.ball_succ
#print axioms Green51SymmetricLayers.ball_mono
#print axioms Green51SymmetricLayers.triple_step
#print axioms Green51SymmetricLayers.three_layers
#print axioms Green51SymmetricLayers.evenCapacity
#print axioms Green51SymmetricLayers.capacity_step
#print axioms Green51SymmetricLayers.capacity_mono
