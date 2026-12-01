import Green91EdgeCutCoordinates
import Green91SignedStarCube

/-! # The conditional one-vertex margin on a residual edge set -/

open Finset Green91EdgeCutCoordinates Green91SignedStarCube Green91UniformTranscriptTail
open Green91AdaptiveQueryCylinder
open scoped symmDiff Classical

namespace Green91ResidualStarScores

variable {n : ℕ}

def star (U : Finset (Sym2 (Fin n))) (v : Fin n) := U.filter (fun e => v ∈ e)

def negative (s : Finset (Fin n)) (R : Finset (Sym2 (Fin n))) := R.filter (fun e => cut s e = -1)

theorem cut_unit (s : Finset (Fin n)) (e : Sym2 (Fin n)) :
    cut s e = 1 ∨ cut s e = -1 := by
  unfold cut Green91CentredBisectionMargins.side
  split <;> simp

theorem star_score (U A : Finset (Sym2 (Fin n))) (s : Finset (Fin n)) (v : Fin n) :
    ∑ e ∈ U, row s v e * observedBit A e =
      2*((((A ∩ star U v) ∆ negative s (star U v)).card : ℕ) : ℤ) - (star U v).card := by
  classical
  let R := star U v
  let W := negative s R
  let K := (A ∩ R) ∆ W
  have hK : K ⊆ R := Finset.symmDiff_subset_union.trans
    (Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _))
  have hR : (∑ e ∈ U, row s v e * observedBit A e) =
      ∑ e ∈ R, cut s e * observedBit A e := by
    dsimp only [R,star]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : v ∈ e <;> simp [row,h]
  have hsum : (∑ e ∈ R, cut s e * observedBit A e) =
      ∑ e ∈ R, (2*(if e ∈ K then (1:ℤ) else 0)-1) := by
    apply Finset.sum_congr rfl
    intro e he
    rcases cut_unit s e with hc|hc <;> by_cases ha : e ∈ A <;>
      simp [K,W,negative,Finset.mem_symmDiff,observedBit,hc,he,ha]
  rw [hR,hsum,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_boole]
  simp only [Finset.filter_mem_eq_inter,Finset.inter_eq_right.2 hK,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  rfl

theorem shifted_margin (U : Finset (Sym2 (Fin n))) (s : Finset (Fin n)) (v : Fin n) (d : ℕ) :
    cube U ∅ (fun A => flag (0 < (d:ℤ) + ∑ e ∈ U, row s v e * observedBit A e)) ≤
      1/2+d*Real.sqrt (2/((star U v).card+1 : ℝ)) := by
  have h (A : Finset (Sym2 (Fin n))) :
      0 < (d:ℤ) + ∑ e ∈ U, row s v e * observedBit A e ↔
      (star U v).card < d + 2*(((A ∩ star U v) ∆ negative s (star U v)).card) := by
    rw [star_score]
    omega
  simp_rw [h]
  exact signed_star U (star U v) (negative s (star U v)) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) d

#print axioms shifted_margin
end Green91ResidualStarScores
