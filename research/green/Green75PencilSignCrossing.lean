import Mathlib

/-! In a signed sweep, one crossing has midpoint score bounded by the size of its jump. -/
namespace Green75PencilSignCrossing
open Finset

def straddles (a b : ℤ) : Prop := (a ≤ 0 ∧ 0 ≤ b) ∨ (b ≤ 0 ∧ 0 ≤ a)

theorem split_sweep {ι : Type*} (w : ι → ℤ) (L : List ι) (hn : L ≠ [])
    (a : ℤ) (ends : straddles a (a-2*(L.map w).sum)) :
    ∃ before x after, L=before++x::after ∧ |a-2*(before.map w).sum-w x| ≤ |w x| := by
  induction L generalizing a with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
    have end' : straddles a ((a-2*w x)-2*(xs.map w).sum) := by
      simpa [sub_sub,List.sum_cons,mul_add] using ends
    by_cases turn : straddles a (a-2*w x)
    · refine ⟨[],x,xs,rfl,?_⟩
      simp only [List.map_nil,List.sum_nil,mul_zero,sub_zero]
      rcases turn with h|h <;> rw [abs_le] <;> cases le_total 0 (w x) with
      | inl pos => rw [abs_of_nonneg pos];omega
      | inr neg => rw [abs_of_nonpos neg];omega
    · have rest : straddles (a-2*w x) ((a-2*w x)-2*(xs.map w).sum) := by
        dsimp [straddles] at *
        omega
      have nonempty : xs≠[] := by intro he;subst xs;exact turn (by simpa using end')
      obtain ⟨P,y,Q,hq,hy⟩ := ih nonempty (a-2*w x) rest
      refine ⟨x::P,y,Q,by simp [hq],?_⟩
      simpa [mul_add,sub_sub] using hy

theorem ordered_crossing (S : Finset ℝ) (ne : S.Nonempty) (w : ℝ → ℤ) :
    ∃ x ∈ S, |∑ y ∈ S, (if x<y then w y else if y<x then -w y else 0)| ≤ |w x| := by
  classical
  let L := S.sort (·≤·)
  have nonempty : L≠[] := by
    obtain ⟨x,hx⟩ := ne
    have hxL : x∈L := (S.mem_sort (·≤·)).mpr hx
    intro eqn;simp [eqn] at hxL
  let a := (L.map w).sum
  have ends : straddles a (a-2*(L.map w).sum) := by dsimp [straddles,a];omega
  obtain ⟨P,x,Q,eqn,bound⟩ := split_sweep w L nonempty a ends
  have sorted : (P++x::Q).Pairwise (·<·) := eqn ▸ S.sortedLT_sort.pairwise
  obtain ⟨_,hxQ,hPQ⟩ := List.pairwise_append.mp sorted
  have hx (y : ℝ) (hy : y∈P) : y<x := hPQ y hy x (by simp)
  have hy (y : ℝ) (h : y∈Q) : x<y := (List.pairwise_cons.mp hxQ).1 y h
  have memx : x∈L := by simp [eqn]
  refine ⟨x,(S.mem_sort (·≤·)).mp memx,?_⟩
  let h (y : ℝ) := if x<y then w y else if y<x then -w y else 0
  have left : P.map h = (P.map w).map Neg.neg := by
    rw [List.map_map]
    apply List.map_congr_left
    intro y hP
    simp [h,(hx y hP).not_gt,hx y hP]
  have right : Q.map h=Q.map w := by
    apply List.map_congr_left
    intro y hQ
    simp [h,hy y hQ]
  have totals : a=(P.map w).sum+w x+(Q.map w).sum := by simp [a,eqn,add_assoc]
  have score : ∑ y ∈ S, h y = -(P.map w).sum+(Q.map w).sum := by
    have nodup : L.Nodup := S.sort_nodup _
    have asList : ∑ y ∈ S,h y=(L.map h).sum := by
      rw [← S.sort_toFinset (·≤·)]
      exact List.sum_toFinset _ nodup
    rw [asList,eqn,List.map_append,List.sum_append,left]
    have neg (R : List ℤ) : (R.map Neg.neg).sum = -R.sum := by
      induction R with
      | nil => simp
      | cons x R ih => simp [ih,add_comm]
    rw [neg]
    simp [h,right]
  change |∑ y ∈ S,h y| ≤ _
  rw [score]
  convert bound using 2
  omega

#print axioms Green75PencilSignCrossing.straddles
#print axioms Green75PencilSignCrossing.split_sweep
#print axioms Green75PencilSignCrossing.ordered_crossing
end Green75PencilSignCrossing
