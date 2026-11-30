import CunninghamJonesMixedResultants

/-! The degree and a subset of the fixed limiting roots distinguish nearby reducible parameters. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

noncomputable def FactorPair.mask {t j : ℕ} (p : FactorPair t j) (e : ℕ) : Finset Dyadic :=
  (model j).roots.toFinset.filter (fun z => radius e<‖atRoot z p.left‖)

def initial (j e : ℕ) := 4*(crossLoss j e+j+4)

theorem distinct_masks {t u j e : ℕ} (hj : 0<j) (ht : bad t j) (hu : bad u j)
    (p : FactorPair t j) (q : FactorPair u j) (good : ¬(2:ℤ)^e∣limitDiscriminant j)
    (lt : t<u) (late : initial j e≤t) (near : 4*(j+1)*(u-t)<t)
    (degree : p.left.natDegree=q.left.natDegree) : p.mask e≠q.mask e := by
  intro masks
  have le : e≤crossLoss j e := by
    unfold crossLoss
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)
  unfold initial at late
  have agree (z : Dyadic) (mem : z∈(model j).roots) :
      radius e<‖atRoot z p.left‖ ↔ radius e<‖atRoot z q.left‖ := by
    have eq : z∈p.mask e ↔ z∈q.mask e := by rw [masks]
    simpa [FactorPair.mask,mem] using eq
  have cross := compatible_resultant hj ht.2.1 hu.2.1 (by omega) (by omega) good p q agree
  have degP := p.total_degree
  have degQ := q.total_degree
  rw [p.left_monic.natDegree_mul p.right_monic] at degP
  rw [q.left_monic.natDegree_mul q.right_monic] at degQ
  have lift := lifted_constant_of_resultant ht.2.1 hu.2.1 le_rfl lt.le (by omega)
    p.left_monic p.right_monic q.left_monic q.right_monic p.product_eq q.product_eq degree.symm
    (by omega) cross
  have bound : 4*((u-t)*(j+1))<t := by simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using near
  have pos := Nat.le_mul_of_pos_right (u-t) (by omega : 0<j+1)
  have ce := same_small_constant lt.le (by omega) p.norm_sq q.norm_sq lift
  have other := q.divides
  rw [← ce] at other
  have gap := common_divisor_gap lt ht.2.1 hu.2.1 p.divides other p.grows
  rw [Nat.add_mul,one_mul] at gap
  omega

#print axioms distinct_masks
end CunninghamChain.JonesFactorCounting
