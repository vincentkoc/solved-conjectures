import Erdos722CyclicLabelPropagation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! Translation on cyclic coordinates gives a common cycle on the free
points. Its large-order powers have no nonempty small invariant set. -/
namespace Erdos722.CyclicPacking
open Equiv Finset
noncomputable section

def turn {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (d : ZMod N) : Perm X :=
  (e.trans (Equiv.addRight d)).trans e.symm

theorem turn_apply {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (d : ZMod N) (x : X) :
    turn e d x=e.symm (e x+d) := rfl

theorem turn_zero {X : Type*} {N : ℕ} (e : X ≃ ZMod N) : turn e 0=1 := by
  ext x
  simp [turn_apply]

theorem turn_mul {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (a b : ZMod N) :
    turn e a*turn e b=turn e (a+b) := by
  ext x
  simp [Perm.mul_apply,turn_apply,add_comm a b,add_assoc]

theorem turn_power {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (n : ℕ) :
    (turn e 1)^n=turn e n := by
  induction n with
  | zero => simp [turn_zero]
  | succ n ih => rw [pow_succ,ih,turn_mul,Nat.cast_succ]

theorem turn_long {X : Type*} {N k : ℕ} (e : X ≃ ZMod N) (d : ZMod N)
    (order : k<addOrderOf d) : LongCycles (turn e d) k := by
  classical
  intro C non small inv
  obtain ⟨x,hx⟩ := non
  let orbit (i : ℕ) := e.symm (e x+i•d)
  have all_mem (i : ℕ) : orbit i∈C := by
    induction i with
    | zero => simpa [orbit] using hx
    | succ i ih =>
      have next := mem_map.mpr (show ∃ z∈C,(turn e d).toEmbedding z=turn e d (orbit i) from
        ⟨_,ih,rfl⟩)
      rw [inv] at next
      simpa [orbit,turn_apply,add_mul,add_assoc] using next
  let enc (i : Fin (k+1)) : C := ⟨orbit i.val,all_mem _⟩
  have inj : Function.Injective enc := by
    intro i j eq
    have base : e x+i.val•d=e x+j.val•d := e.symm.injective (congrArg Subtype.val eq)
    exact Fin.ext (nsmul_injOn_Iio_addOrderOf ((Nat.le_of_lt_succ i.isLt).trans_lt order)
      ((Nat.le_of_lt_succ j.isLt).trans_lt order) (add_left_cancel base))
  have lim := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_fin,Fintype.card_coe] at lim
  omega

theorem order_dvd_invariant_card {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (d : ZMod N)
    (C : Finset X) (stable : C.map (turn e d).toEmbedding=C) : addOrderOf d∣C.card := by
  classical
  have total := congrArg (fun S : Finset X => ∑ x∈S,e x) stable
  simp only [sum_map,Function.Embedding.coeFn_mk,turn_apply,
    apply_symm_apply,sum_add_distrib,sum_const] at total
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  exact add_left_cancel (total.trans (add_zero _).symm)

#print axioms order_dvd_invariant_card
#print axioms turn_power
#print axioms turn_long
end
end Erdos722.CyclicPacking
