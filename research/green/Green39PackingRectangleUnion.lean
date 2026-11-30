import Green39HoleGapMarginal
import Green39SpacingBoxUnions

/-! # Exact union count for several deleted translates at a fixed spacing pair -/

open Finset Green39HoleGapMarginal
open scoped Classical

namespace Green39PackingRectangleUnion

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def hit (i j : I) (n m : ℕ) (b : ℕ → ℕ) (h : ℕ) :=
  (range h).biUnion fun l => box i j n (m-b l-1) (b l)

theorem criterion {i j : I} {n m h : ℕ} {b : ℕ → ℕ} {f : I →₀ ℕ} :
    f ∈ hit i j n m b h ↔
      f ∈ (univ : Finset I).finsuppAntidiag n ∧ ∃ l<h, m-b l-1 ≤ f i ∧ b l ≤ f j := by
  simp only [hit, mem_biUnion, mem_range, box, mem_filter]
  constructor
  · rintro ⟨l,hl,hm,hf⟩
    exact ⟨hm,l,hl,hf⟩
  · rintro ⟨hm,l,hl,hf⟩
    exact ⟨l,hl,hm,hf⟩

/-- In an ordered list of holes, each new rectangle overlaps the union of its
predecessors in the same set as its overlap with the preceding rectangle. -/
theorem overlap (i j : I) (n m d : ℕ) (b : ℕ → ℕ) (order : Monotone b) :
    hit i j n m b (d+1) ∩ box i j n (m-b (d+1)-1) (b (d+1)) =
      box i j n (m-b d-1) (b (d+1)) := by
  ext f
  simp only [mem_inter,criterion,box,mem_filter]
  have h : b d ≤ b (d+1) := order (Nat.le_succ d)
  constructor
  · rintro ⟨⟨hm,l,hl,ha,_⟩,_,_,hr⟩
    have le := order (Nat.le_of_lt_succ hl)
    exact ⟨hm,by omega,hr⟩
  · rintro ⟨hm,ha,hr⟩
    exact ⟨⟨hm,d,Nat.lt_succ_self _,ha,h.trans hr⟩,hm,by omega,hr⟩

theorem add_last (i j : I) (n m d : ℕ) (b : ℕ → ℕ) :
    hit i j n m b (d+1) = hit i j n m b d ∪ box i j n (m-b d-1) (b d) := by
  classical
  simp [hit,range_add_one,union_comm]

theorem exact_count {i j : I} (ij : i≠j) {n m : ℕ} (room : 2*m ≤ n)
    (b : ℕ → ℕ) (order : Monotone b) (d : ℕ) (inside : b d < m) :
    (hit i j n m b (d+1)).card +
        (∑ l ∈ range d, tail (Fintype.card I) n (m-1+(b (l+1)-b l))) =
      (d+1)*tail (Fintype.card I) n (m-1) := by
  induction d with
  | zero =>
    simp [hit,box_card ij (show m-b 0-1+b 0 ≤ n by omega),show m-b 0-1+b 0 = m-1 by omega]
  | succ d ih =>
    have bd : b d ≤ b (d+1) := order (Nat.le_succ d)
    have prev := ih (bd.trans_lt inside)
    have join := card_union_add_card_inter (hit i j n m b (d+1))
      (box i j n (m-b (d+1)-1) (b (d+1)))
    rw [←add_last,overlap i j n m d b order,
      box_card ij (show m-b d-1+b (d+1) ≤ n by omega),
      box_card ij (show m-b (d+1)-1+b (d+1) ≤ n by omega)] at join
    rw [show m-b d-1+b (d+1) = m-1+(b (d+1)-b d) by omega,
      show m-b (d+1)-1+b (d+1)=m-1 by omega] at join
    rw [sum_range_succ]
    change _ = (d+1+1)*_
    rw [Nat.add_mul,one_mul]
    omega

theorem separated_bound {i j : I} (ij : i≠j) {n m : ℕ} (room : 2*m ≤ n)
    (b : ℕ → ℕ) (order : Monotone b) (d s : ℕ) (inside : b d < m)
    (gaps : ∀ l<d, s ≤ b (l+1)-b l) :
    (d+1)*tail (Fintype.card I) n (m-1) ≤
      (hit i j n m b (d+1)).card + d*tail (Fintype.card I) n (m-1+s) := by
  rw [←exact_count ij room b order d inside]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _l ∈ range d, tail (Fintype.card I) n (m-1+s) := by
      apply sum_le_sum
      intro l hl
      have lt := mem_range.mp hl
      have small : b (l+1) < m := (order (Nat.succ_le_of_lt lt)).trans_lt inside
      have : Nonempty I := ⟨i⟩
      exact Green39SpacingBoxUnions.tail_mono Fintype.card_pos
        (Nat.add_le_add_left (gaps l lt) _) (by omega)
    _ = _ := by simp

#print axioms criterion
#print axioms overlap
#print axioms exact_count
#print axioms separated_bound

end Green39PackingRectangleUnion
