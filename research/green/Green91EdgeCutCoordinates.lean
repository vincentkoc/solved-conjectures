import Green91CentredBisectionMargins
import Green91UniformGraphCube
import Green91RevealedMarginBudget
import Mathlib.Data.Sym.Sym2.Order

/-! # Reindex a centred vertex margin by the nonloop graph edges -/

open Finset SimpleGraph Green91CentredBisectionMargins Green91UniformGraphCube
open scoped Classical

namespace Green91EdgeCutCoordinates

variable {n : ℕ}

def cut (s : Finset (Fin n)) (e : Sym2 (Fin n)) : ℤ := side s e.inf e.sup

def row (s : Finset (Fin n)) (v : Fin n) (e : Sym2 (Fin n)) : ℤ :=
  if v ∈ e then cut s e else 0

def observedBit (A : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : ℤ :=
  if e ∈ A then 1 else -1

theorem cut_pair (s : Finset (Fin n)) (v w : Fin n) :
    cut s s(v,w) = side s v w := by
  rcases le_total v w with h|h
  · simp [cut,inf_eq_left.2 h,sup_eq_right.2 h]
  · simp only [cut,Sym2.inf_mk,Sym2.sup_mk,inf_eq_right.2 h,sup_eq_left.2 h]
    unfold side
    by_cases hv : v ∈ s <;> by_cases hw : w ∈ s <;> simp [hv,hw]

theorem pair_mem {v w : Fin n} : s(v,w) ∈ edges n ↔ v ≠ w := by
  simp [edges]

theorem centred_sum (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    noise G s v = ∑ e ∈ edges n, row s v e * observedBit G.edgeFinset e := by
  classical
  have eq : (∑ e ∈ edges n, row s v e * observedBit G.edgeFinset e) =
      ∑ e ∈ (edges n).filter (fun e => v ∈ e), cut s e * observedBit G.edgeFinset e := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : v ∈ e <;> simp [row,h]
  rw [eq]
  unfold noise
  apply Finset.sum_bij (fun w _ => s(v,w))
  · intro w hw; exact mem_filter.2 ⟨pair_mem.2 (mem_erase.1 hw).1.symm,Sym2.mem_mk_left _ _⟩
  · intro x _ y _ h; exact Sym2.congr_right.1 h
  · intro e he
    obtain ⟨hr,hm⟩ := mem_filter.1 he
    have hn : ¬e.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset hr
    exact ⟨Sym2.Mem.other hm,mem_erase.2 ⟨Sym2.other_ne hn hm,mem_univ _⟩,Sym2.other_spec hm⟩
  · intro w _
    simp [cut_pair,edgeBit,observedBit]

theorem margin_sum (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (v : Fin n) :
    2*Green91.friendliness G s v = offset s v +
      ∑ e ∈ edges n, row s v e * observedBit G.edgeFinset e := by
  rw [literal_margin,centred_sum]

theorem weight_cast (s : Finset (Fin n)) (v : Fin n) {e : Sym2 (Fin n)}
    (he : e ∈ edges n) :
    ((row s v e : ℤ) : ℝ) =
      Green91RevealedMarginBudget.weight Sym2.inf Sym2.sup (fun w => decide (w ∈ s)) v e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hn := pair_mem.1 he
    rw [row,cut_pair]
    dsimp [Green91RevealedMarginBudget.weight,Green91RevealedMarginBudget.parity,side]
    rcases le_total x y with h|h
    · simp only [inf_eq_left.2 h,sup_eq_right.2 h]
      by_cases hx : x=v <;> by_cases hy : y=v <;> by_cases ha : x ∈ s <;> by_cases hb : y ∈ s <;>
        simp_all [Sym2.mem_iff,eq_comm]
    · simp only [inf_eq_right.2 h,sup_eq_left.2 h]
      by_cases hx : x=v <;> by_cases hy : y=v <;> by_cases ha : x ∈ s <;> by_cases hb : y ∈ s <;>
        simp_all [Sym2.mem_iff,eq_comm]

#print axioms margin_sum
#print axioms weight_cast
end Green91EdgeCutCoordinates
