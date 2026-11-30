import Green51GraphOutputOccupancy
import Mathlib.Tactic

/-! # Proper colourings of a four-cycle by its two opposite vertices -/

open scoped Pointwise

open Finset
namespace Green51GraphDoubleCovariance
open scoped Classical
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

def neighbors (a c : Y) := ((univ : Finset Y).erase a).erase c

def proper_squares (Y : Type*) [Fintype Y] [DecidableEq Y] :
    Finset (Σ _ : Y×Y, Y×Y) :=
  univ.sigma fun p => (neighbors p.1 p.2) ×ˢ (neighbors p.1 p.2)

theorem neighbor_count (a c : Y) : (neighbors a c).card =
    if c=a then Fintype.card Y-1 else Fintype.card Y-2 := by
  by_cases h : c=a
  · subst c;simp [neighbors]
  · simp [neighbors,h,card_erase_of_mem,mem_erase,h] <;> omega

theorem square_count : (proper_squares Y).card =
    Fintype.card Y*((Fintype.card Y-1)^2+(Fintype.card Y-1)*(Fintype.card Y-2)^2) := by
  classical
  rw [proper_squares,card_sigma,Fintype.sum_prod_type]
  simp only [card_product,neighbor_count,←sq,apply_ite (fun n : ℕ => n^2)]
  have row (a : Y) : (∑ c : Y, (if c=a then (Fintype.card Y-1)^2 else (Fintype.card Y-2)^2)) =
      (Fintype.card Y-1)^2+(Fintype.card Y-1)*(Fintype.card Y-2)^2 := by
    rw [←sum_erase_add _ _ (mem_univ a),if_pos rfl]
    have eq : (∑ c∈univ.erase a, if c=a then (Fintype.card Y-1)^2 else (Fintype.card Y-2)^2) =
        ∑ _c∈univ.erase a, (Fintype.card Y-2)^2 :=
      sum_congr rfl fun c hc => if_neg (ne_of_mem_erase hc)
    rw [eq]
    simp [add_comm,card_erase_of_mem]
  simp [row]

theorem real_square_count (q : ℕ) (hq : 2≤q) (Y : Type*) [Fintype Y] [DecidableEq Y]
    (sz : Fintype.card Y=q) :
    ((proper_squares Y).card:ℝ) = ((q:ℝ)-1)^4+((q:ℝ)-1) := by
  rw [square_count,sz]
  push_cast [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub hq]
  ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.neighbors
#print axioms Green51GraphDoubleCovariance.proper_squares
#print axioms Green51GraphDoubleCovariance.neighbor_count
#print axioms Green51GraphDoubleCovariance.square_count
#print axioms Green51GraphDoubleCovariance.real_square_count
