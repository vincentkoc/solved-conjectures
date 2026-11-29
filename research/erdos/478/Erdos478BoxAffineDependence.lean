import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A bounded integral affine relation among r+2 points of an r-dimensional
integer box. The coefficient bound follows by counting bounded sums around
one chosen point, and permits dependent coordinates or coincident points. -/
namespace Erdos478.AffineEndpointSets
open Finset
noncomputable section

def coefficientBound (r H : ℕ) := ((r+1)*H+1)^r

theorem box_dependence (r H : ℕ) (v : Fin (r+1) → Fin r → ℕ) (z : Fin r → ℕ)
    (hv : ∀ i j,v i j≤H) (hz : ∀ j,z j≤H) :
    ∃ a : Fin (r+1) → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤coefficientBound r H) ∧
      ∀ j,∑ i,a i*((v i j:ℤ)-z j)=0 := by
  let s := r+1
  let B := coefficientBound r H
  have bp : 0<B := by dsimp [B,coefficientBound];positivity
  let weights := Fin s → Fin (B+1)
  let value (u : weights) (j : Fin r) :=
    ∑ i,((u i).val*v i j+(B-(u i).val)*z j)
  have bound (u : weights) (j : Fin r) : value u j≤s*B*H := by
    have term (i : Fin s) : (u i).val*v i j+(B-(u i).val)*z j≤B*H := by
      have cap : (u i).val≤B := Nat.le_of_lt_succ (u i).isLt
      calc
        _≤(u i).val*H+(B-(u i).val)*H := Nat.add_le_add
          (Nat.mul_le_mul_left _ (hv i j)) (Nat.mul_le_mul_left _ (hz j))
        _=_ := by rw [←Nat.add_mul,Nat.add_sub_of_le cap]
    simpa [value,Nat.mul_assoc] using sum_le_sum (s:=univ) (fun i _ => term i)
  let encode (u : weights) (j : Fin r) : Fin (s*B*H+1) := ⟨_,Nat.lt_succ_of_le (bound u j)⟩
  have strict : (s*B*H+1)^r<(B+1)^s := by
    calc
      _≤((s*H+1)*B)^r := Nat.pow_le_pow_left ((Nat.add_le_add_left bp (s*B*H)).trans_eq (by ring)) _
      _=B^s := by rw [mul_pow];change B*B^r=B^(r+1);rw [pow_succ']
      _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _)
  obtain ⟨u,w,diff,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt encode (by
    simpa only [weights,Fintype.card_pi_const,Fintype.card_fin] using strict)
  let a (i : Fin s) : ℤ := (u i).val-(w i).val
  have nz : a≠0 := by
    intro zero
    apply diff
    funext i
    apply Fin.ext
    have h := congrFun zero i
    change (u i).val-(w i).val=(0:ℤ) at h
    omega
  refine ⟨a,nz,fun i => by dsimp [a];have := (u i).isLt;have := (w i).isLt;dsimp [B] at *;omega,?_⟩
  intro j
  have same : value u j=value w j := congrArg Fin.val (congrFun eq j)
  have lift (b : weights) :
      (value b j:ℤ)=∑ i,(((b i).val:ℤ)*v i j+((B:ℤ)-(b i).val)*z j) := by
    dsimp [value]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [Int.ofNat_sub (Nat.le_of_lt_succ (b i).isLt)]
  have equal := (lift u).symm.trans ((congrArg (fun x : ℕ => (x:ℤ)) same).trans (lift w))
  rw [←sub_eq_zero,←sum_sub_distrib] at equal
  convert equal using 1
  apply sum_congr rfl
  intro i _
  dsimp [a]
  ring

#print axioms box_dependence
end
end Erdos478.AffineEndpointSets
