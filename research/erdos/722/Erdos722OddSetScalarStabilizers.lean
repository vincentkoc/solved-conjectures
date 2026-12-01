import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

open Finset

namespace Erdos722.OffPencil

variable {K : Type*} [Field K] [DecidableEq K]

def scalarImage (a b : K) (B : Finset K) := B.image (fun x => a*x+b)

omit [DecidableEq K] in
theorem affine_inj {a : K} (ha : a ≠ 0) (b : K) : Function.Injective (fun x => a*x+b) := by
  intro x y same
  exact mul_left_cancel₀ ha (add_right_cancel same)

theorem centered_product (B : Finset K) {a b c : K} (ha : a ≠ 0)
    (fixed : a*c+b = c) (setEq : scalarImage a b B = B) : a^(B.erase c).card = 1 := by
  let T (x : K) := a*x+b
  have inj : Function.Injective T := affine_inj ha b
  have tc : T c = c := fixed
  have erased : (B.erase c).image T = B.erase c := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp hy).1 (inj (eq.trans tc.symm)),
        setEq ▸ mem_image_of_mem T (mem_erase.mp hy).2⟩
    · intro hx
      have inB : x ∈ scalarImage a b B := by rw [setEq];exact (mem_erase.mp hx).2
      obtain ⟨y,hy,eq⟩ := mem_image.mp inB
      refine mem_image.mpr ⟨y,mem_erase.mpr ⟨?_,hy⟩,eq⟩
      intro yc
      exact (mem_erase.mp hx).1 (eq.symm.trans (yc ▸ tc))
  let P := ∏ x ∈ B.erase c, (x-c)
  have nz : P ≠ 0 := prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (mem_erase.mp hx).1
  have each (x : K) : T x-c = a*(x-c) := by dsimp [T];linear_combination fixed
  have same := congrArg (fun U : Finset K => ∏ x ∈ U, (x-c)) erased
  change (∏ x ∈ (B.erase c).image T, (x-c)) = ∏ x ∈ B.erase c, (x-c) at same
  rw [prod_image inj.injOn] at same
  simp_rw [each] at same
  rw [prod_mul_distrib,prod_const] at same
  exact mul_right_cancel₀ nz (show a^(B.erase c).card*P = 1*P by simpa only [one_mul] using same)

theorem odd_set_stabilizer [CharP K 2] (B : Finset K) {q : ℕ} (eqsize : B.card = q+1)
    (zero : (q : K) = 0) {a b : K} (ha : a ≠ 0) (base : a^q=a) (stable : scalarImage a b B=B) :
    a=1 ∧ b=0 := by
  let c := ∑ x ∈ B, x
  have hsum := congrArg (fun U : Finset K => ∑ x ∈ U, x) stable
  change (∑ x ∈ B.image (fun x => a*x+b),x) = c at hsum
  rw [sum_image (affine_inj ha b).injOn,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    eqsize,Nat.cast_add_one,zero,zero_add,one_mul] at hsum
  have fixed : a*c+b=c := hsum
  have power := centered_product B ha fixed stable
  have am : a=1 := by
    by_cases hc : c ∈ B
    · rw [card_erase_of_mem hc,eqsize,Nat.add_sub_cancel,base] at power
      exact power
    · rw [erase_eq_of_notMem hc,eqsize,pow_succ,base,mul_self_eq_one_iff] at power
      exact power.elim id (fun h => h.trans (CharTwo.neg_eq _))
  refine ⟨am,?_⟩
  simpa only [am,one_mul,add_eq_left] using fixed

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.centered_product
#print axioms Erdos722.OffPencil.odd_set_stabilizer
