import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The two residue classes 0 and -1 receive half weight.
Over a complete column cycle the total weight factors exactly. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Finset
open scoped Function Classical
noncomputable section

def marked {n : ℕ} (x : ZMod n) : Prop := x=0 ∨ x= -1

def halfWeight {n : ℕ} (x : ZMod n) : ℝ := if marked x then 1/2 else 1

theorem sum_halfWeight {n : ℕ} [NeZero n] (hn : 1<n) :
    ∑ x : ZMod n,halfWeight x=(n:ℝ)-1 := by
  have nz : (-1:ZMod n)≠0 := by
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact neg_ne_zero.mpr one_ne_zero
  have eq (x : ZMod n) : halfWeight x=1-(if x=0 then (1/2:ℝ) else 0)-
      (if x= -1 then 1/2 else 0) := by
    by_cases a : x=0 <;> by_cases b : x= -1 <;> simp_all [halfWeight,marked] <;> norm_num
  simp_rw [eq,Finset.sum_sub_distrib]
  simp [ZMod.card] <;> ring

theorem weighted_cycle {ι : Type*} [Fintype ι] (q : ι → ℕ) [∀ i,NeZero (q i)]
    [NeZero (∏ i,q i)] (large : ∀ i, 1<q i) (cop : Pairwise (Nat.Coprime.onFun q)) :
    ∑ x : ZMod (∏ i,q i), ∏ i,halfWeight (ZMod.prodEquivPi q cop x i)=∏ i,((q i:ℝ)-1) := by
  classical
  calc _ = ∑ y : (i : ι) → ZMod (q i), ∏ i,halfWeight (y i) :=
         (ZMod.prodEquivPi q cop).toEquiv.sum_comp _
       _ = ∏ i,∑ y : ZMod (q i),halfWeight y := (Fintype.prod_sum _).symm
       _ = _ := Finset.prod_congr rfl (fun i _ => sum_halfWeight (large i))

#print axioms sum_halfWeight
#print axioms weighted_cycle
end
end Arxiv.«2211.10788».DeterminantRows
