import RunnerPrimitiveRelations
import Mathlib.GroupTheory.Index

/-! A primitive normal imposes one full congruence after deleting a maximal coordinate. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

def rowMap {k A : ℕ} (b : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    (Fin k → ZMod A) →+ ZMod A where
  toFun x := ∑ j,(b (i.succAbove j):ZMod A)*x j
  map_zero' := by simp
  map_add' x y := by simp [mul_add,sum_add_distrib]

theorem row_surjective {k A : ℕ} (b : Fin (k+1) → ℤ) (i : Fin (k+1))
    (hp : primitiveRow b) (hA : A=(b i).natAbs) :
    Function.Surjective (rowMap (A:=A) b i) := by
  have hpiv : (b i:ZMod A)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rw [hA,Int.natCast_natAbs]
    exact abs_dvd_self _
  obtain ⟨z,hz⟩ := hp
  have hsum : (∑ j,(z j:ZMod A)*(b j:ZMod A))=1 := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_one] using congrArg (fun x : ℤ => (x:ZMod A)) hz
  rw [Fin.sum_univ_succAbove _ i,hpiv,mul_zero,zero_add] at hsum
  intro y
  refine ⟨fun j => (z (i.succAbove j):ZMod A)*y,?_⟩
  change ∑ j,(b (i.succAbove j):ZMod A)*((z (i.succAbove j):ZMod A)*y)=y
  calc
    _ = (∑ j,(z (i.succAbove j):ZMod A)*b (i.succAbove j))*y := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [hsum,one_mul]

theorem kernel_size {k A : ℕ} [NeZero A] (b : Fin (k+1) → ℤ) (i : Fin (k+1))
    (hp : primitiveRow b) (hA : A=(b i).natAbs) :
    Nat.card (rowMap (A:=A) b i).ker * A = A^k := by
  let f := rowMap (A:=A) b i
  have h := f.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (row_surjective b i hp hA)] at h
  simpa [Nat.card_eq_fintype_card,ZMod.card,Fintype.card_pi] using h

theorem delete_equation {k A : ℕ} (b : Fin (k+1) → ℤ) (i : Fin (k+1)) (hA : A=(b i).natAbs)
    (v : Fin (k+1) → ℕ) (he : (∑ j,b j*(v j:ℤ))=0) :
    rowMap (A:=A) b i (fun j => (v (i.succAbove j):ZMod A))=0 := by
  have hpiv : (b i:ZMod A)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rw [hA,Int.natCast_natAbs]
    exact abs_dvd_self _
  have hm : (∑ j,(b j:ZMod A)*(v j:ZMod A))=0 := by
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero] using congrArg (fun x : ℤ => (x:ZMod A)) he
  rw [Fin.sum_univ_succAbove _ i,hpiv,zero_mul,zero_add] at hm
  exact hm

#print axioms LonelyRunnerConjecture.HalfScale.row_surjective
#print axioms LonelyRunnerConjecture.HalfScale.kernel_size

end LonelyRunnerConjecture.HalfScale
