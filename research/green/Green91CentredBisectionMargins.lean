import FormalConjectures.GreensOpenProblems.«91»

/-! # Centering the literal friendly-vertex margin of a bisection -/

open Finset Green91
open scoped Classical

namespace Green91CentredBisectionMargins

variable {n : ℕ}

def side (s : Finset (Fin n)) (v w : Fin n) : ℤ :=
  if (w ∈ s ↔ v ∈ s) then 1 else -1

def offset (s : Finset (Fin n)) (v : Fin n) : ℤ := (∑ w, side s v w)-1

noncomputable def edgeBit (G : SimpleGraph (Fin n)) (v w : Fin n) : ℤ :=
  if G.Adj v w then 1 else -1

noncomputable def noise (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) : ℤ :=
  ∑ w ∈ Finset.univ.erase v, side s v w * edgeBit G v w

theorem literal_margin (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    2*friendliness G s v = offset s v + noise G s v := by
  classical
  have he := Finset.sum_erase_add Finset.univ (fun w => side s v w * edgeBit G v w) (mem_univ v)
  have hd : side s v v * edgeBit G v v = -1 := by simp [side,edgeBit]
  rw [hd] at he
  unfold noise offset
  have pair (w : Fin n) :
      2*((if G.Adj v w ∧ (w ∈ s ↔ v ∈ s) then (1:ℤ) else 0) -
        (if G.Adj v w ∧ ¬(w ∈ s ↔ v ∈ s) then (1:ℤ) else 0)) =
        side s v w + side s v w * edgeBit G v w := by
    by_cases ha : G.Adj v w <;> by_cases hs : w ∈ s ↔ v ∈ s <;> simp [ha,hs,side,edgeBit]
  have total := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
    (fun w _ => pair w)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib] at total
  simp only [Finset.sum_boole] at total
  unfold friendliness
  linarith only [he,total]

theorem offset_eq (s : Finset (Fin n)) (v : Fin n) :
    offset s v = if v ∈ s then 2*(s.card : ℤ)-n-1 else n-2*(s.card : ℤ)-1 := by
  classical
  by_cases hv : v ∈ s
  · have h (w : Fin n) : side s v w = 2*(if w ∈ s then (1:ℤ) else 0)-1 := by
      by_cases hw : w ∈ s <;> simp [side,hw,hv]
    simp only [offset,h,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,if_pos hv]
    simp
  · have h (w : Fin n) : side s v w = 1-2*(if w ∈ s then (1:ℤ) else 0) := by
      by_cases hw : w ∈ s <;> simp [side,hw,hv]
    simp only [offset,h,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,if_neg hv]
    simp

theorem bisection_offset (s : Finset (Fin n)) (hs : s.card = n/2) (v : Fin n) :
    offset s v ≤ 0 := by
  rw [offset_eq]
  split <;> omega

#print axioms literal_margin
#print axioms bisection_offset
end Green91CentredBisectionMargins
