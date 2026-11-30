import Green39SpacingBoxes
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A union bound using the total cost of each spacing box -/

open Finset Green39SpacingBoxes Green39HoleGapMarginal
open scoped Classical

namespace Green39SpacingBoxUnions

theorem tail_mono {k n a b : ℕ} (kp : 0 < k) (ab : a ≤ b) (fit : b ≤ n) :
    tail k n b ≤ tail k n a := by
  have top {v : ℕ} (room : v ≤ n) : tail k n v=(k+n-1-v).choose (k-1) := by
    unfold tail
    rw [← Nat.choose_symm (show n-v ≤ k+(n-v)-1 by omega)]
    have total : k+(n-v)-1=k+n-1-v := by omega
    rw [show k+(n-v)-1-(n-v)=k-1 by omega, total]
  rw [top fit, top (ab.trans fit)]
  apply Nat.choose_le_choose
  omega

variable {α ι B : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] [Fintype B]

theorem upper (e : α ↪ ι) (v : B → α → ℕ) (P : (ι →₀ ℕ) → Prop) {n d : ℕ}
    (nonempty : 0 < Fintype.card ι)
    (cost : ∀ b, d ≤ ∑ a, v b a)
    (select : ∀ f, P f → ∃ b, ∀ a, v b a ≤ f (e a)) :
    (((univ : Finset ι).finsuppAntidiag n).filter P).card ≤
      Fintype.card B * tail (Fintype.card ι) n d := by
  classical
  let S := (univ : Finset ι).finsuppAntidiag n
  let T := fun b => S.filter (fun f => ∀ a, v b a ≤ f (e a))
  have one (b : B) : (T b).card ≤ tail (Fintype.card ι) n d := by
    by_cases room : (∑ a, v b a) ≤ n
    · rw [show (T b).card=tail (Fintype.card ι) n (∑ a, v b a) from count e (v b) n room]
      exact tail_mono nonempty (cost b) room
    · have empty : T b=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro f hf
        obtain ⟨inS,good⟩ := mem_filter.mp hf
        have lower := (satisfied e (v b) f).mpr good
        have le := sum_le_sum (s:=univ) (fun i _ => lower i)
        rw [total] at le
        exact room (le.trans_eq (mem_finsuppAntidiag.mp inS).1)
      simp [empty]
  have subset : S.filter P ⊆ univ.biUnion T := by
    intro f hf
    obtain ⟨inS,hP⟩ := mem_filter.mp hf
    obtain ⟨b,hit⟩ := select f hP
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨inS,hit⟩⟩
  calc
    _ ≤ (univ.biUnion T).card := card_le_card subset
    _ ≤ ∑ b, (T b).card := card_biUnion_le
    _ ≤ ∑ _b : B, tail (Fintype.card ι) n d := sum_le_sum (fun b _ => one b)
    _ = _ := by simp

#print axioms tail_mono
#print axioms upper

end Green39SpacingBoxUnions
