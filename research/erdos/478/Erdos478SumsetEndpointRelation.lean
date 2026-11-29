import Erdos478BoundedDoublingGrowth
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! An iterated sumset cannot accommodate every bounded affine combination
of selected endpoints if its cardinality is smaller than the weight grid. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Pointwise BigOperators
noncomputable section

private theorem weighted_sum_mem {p s B : ℕ} (A : Finset (ZMod p)) {x : Fin s → ZMod p} {z : ZMod p}
    (inside : ∀ i,x i∈A) (centre : z∈A) (u : Fin s → Fin (B+1)) :
    (∑ i,((u i).val • x i+(B-(u i).val) • z))∈(s*B) • A := by
  have term (i : Fin s) : (u i).val • x i+(B-(u i).val) • z∈B • A := by
    have le := Nat.le_of_lt_succ (u i).isLt
    have both := add_mem_add (nsmul_mem_nsmul (n:=(u i).val) (inside i))
      (nsmul_mem_nsmul (n:=B-(u i).val) centre)
    simpa only [←add_nsmul,Nat.add_sub_of_le le] using both
  have build (T : Finset (Fin s)) : (∑ i∈T,((u i).val • x i+(B-(u i).val) • z))∈(T.card*B) • A := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T fresh ih =>
      rw [sum_insert fresh,card_insert_of_notMem fresh,Nat.add_mul,one_mul,Nat.add_comm,add_nsmul]
      exact add_mem_add (term i) ih
  simpa only [card_univ,Fintype.card_fin] using build univ

theorem relation_of_sumset_size {p s B : ℕ} (A : Finset (ZMod p)) (x : Fin s → ZMod p) (z : ZMod p)
    (inside : ∀ i,x i∈A) (centre : z∈A) (small : ((s*B) • A).card<(B+1)^s) :
    ∃ a : Fin s → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧
      ∑ i,(a i:ZMod p)*x i=(∑ i,(a i:ZMod p))*z := by
  classical
  let V (u : Fin s → Fin (B+1)) := ∑ i,((u i).val • x i+(B-(u i).val) • z)
  let enc (u : Fin s → Fin (B+1)) : ↥((s*B) • A) := ⟨V u,weighted_sum_mem A inside centre u⟩
  obtain ⟨u,w,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc (by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using small)
  let a (i : Fin s) : ℤ := (u i).val-(w i).val
  have non : a≠0 := by
    intro h
    apply ne
    funext i
    apply Fin.ext
    have hi := congrFun h i
    change (u i).val-(w i).val=(0:ℤ) at hi
    omega
  refine ⟨a,non,fun i => by dsimp [a];have := (u i).isLt;have := (w i).isLt;omega,?_⟩
  have same : V u=V w := congrArg Subtype.val eq
  have term (c : Fin s → Fin (B+1)) (i : Fin s) :
      (c i).val • x i+(B-(c i).val) • z=((c i).val:ZMod p)*(x i-z)+(B:ZMod p)*z := by
    rw [nsmul_eq_mul,nsmul_eq_mul,Nat.cast_sub (Nat.le_of_lt_succ (c i).isLt)]
    ring
  simp only [V,term,sum_add_distrib,add_left_inj] at same
  have zero : ∑ i,(a i:ZMod p)*(x i-z)=0 := by
    simpa only [a,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,sub_eq_zero] using same
  simpa only [mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] using zero

#print axioms relation_of_sumset_size
end
end Erdos478.DoublingErasures
