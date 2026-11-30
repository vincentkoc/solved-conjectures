import Erdos478SparsePairCapacity

/-! Increasing the stage preserves every previously allowed sparse chart at its original support size. -/
namespace Erdos478.SparseCoordinates
open Finset
open scoped Pointwise
noncomputable section

theorem sparse_size_mono {n p t i j : ℕ} (pp : 0<p) (le : i≤j) (size : n^(t*i+1)≤p^i) :
    n^(t*j+1)≤p^j := by
  have power : n^t≤p := by
    by_cases small : n≤1
    · exact (Nat.pow_le_pow_left small t).trans (by simpa using (show 1≤p by omega))
    by_contra! bad
    have np : 0<n := by omega
    have positive : 0<(n^t)^i := pow_pos (pow_pos np _) _
    have strict := Nat.mul_lt_mul_of_pos_left (by omega : 1<n) positive
    rw [Nat.mul_one] at strict
    rw [pow_succ,pow_mul] at size
    exact strict.not_ge (size.trans (Nat.pow_le_pow_left bad.le _))
  induction j,le using Nat.le_induction with
  | base => exact size
  | succ j _ ih =>
    rw [show t*(j+1)+1=t*j+1+t by ring,pow_add,pow_succ p]
    exact Nat.mul_le_mul ih power

theorem sparse_carrier_mono {p i j : ℕ} (pp : 0<p) (le : i≤j) (W : Finset ℕ) :
    SparseCarrier p i i i W → SparseCarrier p j j j W := by
  rintro ⟨t,td,e,c,w,C,inj,pos,sm,nc,dbl,size,contains⟩
  exact ⟨t,td.trans le,e,c,w,C,inj,pos,fun l => (sm l).trans le,nc,
    dbl.trans (Nat.mul_le_mul_right _ le),sparse_size_mono pp le size,contains⟩

#print axioms sparse_size_mono
#print axioms sparse_carrier_mono
end
end Erdos478.SparseCoordinates
