import Erdos478PencilPairCapacity

/-! The admissible carrier sizes increase to the square-root threshold with the joint budget. -/
namespace Erdos478.QuadraticPencils
open Finset
open scoped Pointwise
noncomputable section

theorem carrier_size_mono {n p i j : ℕ} (pp : 0<p) (le : i≤j) (size : n^(2*i+1)≤p^i) :
    n^(2*j+1)≤p^j := by
  have square : n^2≤p := by
    by_cases small : n≤1
    · exact (Nat.pow_le_pow_left small 2).trans (by simpa using (show 1≤p by omega))
    by_contra! bad
    have np : 0<n := by omega
    have pos : 0<(n^2)^i := pow_pos (pow_pos np _) _
    have strict := Nat.mul_lt_mul_of_pos_left (by omega : 1<n) pos
    rw [Nat.mul_one] at strict
    rw [pow_succ,pow_mul] at size
    exact strict.not_ge (size.trans (Nat.pow_le_pow_left bad.le _))
  induction j,le using Nat.le_induction with
  | base => exact size
  | succ j _ ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,pow_succ p]
    exact Nat.mul_le_mul ih square

theorem pencil_carrier_mono {p i j : ℕ} (pp : 0<p) (le : i≤j) (W : Finset ℕ) :
    PencilCarrier p i i W → PencilCarrier p j j W := by
  rintro ⟨u,v,w,C,nc,dbl,size,inc⟩
  exact ⟨u,v,w,C,nc,dbl.trans (Nat.mul_le_mul_right _ le),carrier_size_mono pp le size,inc⟩

#print axioms carrier_size_mono
#print axioms pencil_carrier_mono
end
end Erdos478.QuadraticPencils
