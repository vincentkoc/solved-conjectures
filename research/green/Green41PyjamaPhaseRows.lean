import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-! # Reduction of a zero-sum triple to a signed row of short residues -/

namespace Green41PyjamaPhaseRows

open Finset

def Near (ε x : ℝ) : Prop := ∃ k : ℤ, |x-(k:ℝ)| ≤ ε

theorem between {x : ℝ} (h : ¬Near (2/7) x) : 2/7 < x-(⌊x⌋:ℝ) ∧ x-(⌊x⌋:ℝ) < 5/7 := by
  have a : 2/7 < |x-(⌊x⌋:ℝ)| := lt_of_not_ge (fun u => h ⟨⌊x⌋,u⟩)
  have b : 2/7 < |x-((⌊x⌋+1:ℤ):ℝ)| := lt_of_not_ge (fun u => h ⟨⌊x⌋+1,u⟩)
  have low := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  rw [abs_of_nonneg (by linarith)] at a
  push_cast at b
  rw [abs_of_neg (by linarith)] at b
  exact ⟨a,by linarith⟩

theorem third {p : Fin 3 → ℝ} (s : ∑ j,p j=1) (h : ∀ i, 2/7<p i) (i : Fin 3) : p i<3/7 := by
  have := h 0
  have := h 1
  have := h 2
  simp [Fin.sum_univ_succ] at s
  fin_cases i <;> dsimp <;> linarith

def Row (s : ℤ) (p : Fin 3 → ℝ) : Prop :=
  (s=1 ∨ s = -1) ∧ ∑ j,p j=(s:ℝ) ∧ ∀ i, 2/7<(s:ℝ)*p i ∧ (s:ℝ)*p i<3/7

theorem represent (u : Fin 3 → ℝ) (hu : ∑ j,u j=0) (h : ∀ j, ¬Near (2/7) (u j)) :
    ∃ (s : ℤ) (k : Fin 3 → ℤ), Row s (fun j => u j-(k j:ℝ)) := by
  let k (j : Fin 3) := ⌊u j⌋
  let p (j : Fin 3) := u j-(k j:ℝ)
  have bound (j) : 2/7<p j ∧ p j<5/7 := between (h j)
  let m : ℤ := -(∑ j,k j)
  have sum : ∑ j,p j = (m:ℝ) := by simp [p,m,Finset.sum_sub_distrib,hu]
  have p0 := bound 0
  have p1 := bound 1
  have p2 := bound 2
  have split : m=1 ∨ m=2 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at sum
    have lo : (0:ℝ)<m := by norm_num at sum; linarith
    have hi : (m:ℝ)<3 := by norm_num at sum; linarith
    have l : (0:ℤ)<m := by exact_mod_cast lo
    have u : m<(3:ℤ) := by exact_mod_cast hi
    omega
  rcases split with hm|hm
  · refine ⟨1,k,Or.inl rfl,by simpa [hm,p] using sum,?_⟩
    intro j
    have v := third (sum.trans (by simp [hm])) (fun i => (bound i).1) j
    simpa only [Int.cast_one,one_mul] using And.intro (bound j).1 v
  · let q (i : Fin 3) := 1-p i
    have sq : ∑ i,q i=1 := by simp [q,Finset.sum_sub_distrib,sum,hm]; norm_num
    have hq (i) : 2/7 < q i := by dsimp [q]; linarith [(bound i).2]
    refine ⟨-1,fun j => k j+1,Or.inr rfl,?_,?_⟩
    · have eq (j) : u j-((k j+1:ℤ):ℝ) = -q j := by dsimp [q,p]; push_cast; ring
      simp_rw [eq,Finset.sum_neg_distrib,sq]
      norm_num
    · intro j
      have hv := third sq hq j
      have hl := hq j
      dsimp [q,p] at hv hl
      push_cast
      constructor <;> linarith

end Green41PyjamaPhaseRows

#print axioms Green41PyjamaPhaseRows.represent
