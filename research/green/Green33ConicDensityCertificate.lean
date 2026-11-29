import Green33ConicAdjacentSeeds

/-! A numerical certificate in terms of the maximal cyclic order constant. -/

open Finset Green33MaximalOrders Green33ApproximateCovers Green33Hyperbola
open scoped Classical

namespace Green33AffineSecants

private theorem choose_growth (a r : ℕ) :
    (a+r).choose 2 ≤ a.choose 2+r*(a+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ,Nat.choose_succ_succ]
    simp only [Nat.choose_one_right]
    nlinarith

theorem adjacent_bound {N : ℕ+} {k d : ℕ} (h : AdjacentSeed N k d) :
    (N:ℝ) ≤ orderConstant*((k:ℝ)+2*Real.sqrt d)^2 := by
  obtain ⟨M,hm,A,sz,le⟩ := h
  have ord : N.val ≤ M.val := by rcases hm with hm|hm|hm <;> omega
  have hc := (show (0:ℝ)≤7/18 by norm_num).trans orderConstant_bounds.1
  have rhs := finite_certificate A
  rw [sz] at rhs
  have grow := Real.sqrt_le_sqrt (show ((strictSums A)ᶜ.card:ℝ)≤d by exact_mod_cast le)
  exact (show (N:ℝ)≤M by exact_mod_cast ord).trans
    (rhs.trans (mul_le_mul_of_nonneg_left (by gcongr) hc))

variable (N : ℕ+) [Fact (N.val+1).Prime]
noncomputable section
local instance : DecidableEq (PrimeField N) := Classical.decEq _

/-- Write p for the field order, k for the number of points, r for the number
off the conic, and d for the missing directions. Either the two-line counting
bound holds, or p−1 is controlled by a repaired strict cyclic seed. -/
theorem conic_density_certificate (odd : (2:PrimeField N)≠0)
    (Q : Equation (PrimeField N)) (hq : Q.Nonzero) (P : Finset (PrimeField N×PrimeField N)) :
    let k := P.card
    let r := (Q.outside N P).card
    let e := (directions P)ᶜ.card+r*k
    4*(N.val+2)≤k^2+8+4*e ∨ (N:ℝ)≤orderConstant*((k:ℝ)+2*Real.sqrt e)^2 := by
  classical
  dsimp only
  let r := (Q.outside N P).card
  have sub : r≤P.card := card_filter_le ..
  have split : P.card-r+r=P.card := Nat.sub_add_cancel sub
  have grow := choose_growth (P.card-r) r
  rw [split] at grow
  have loss : P.card.choose 2-(P.card-r).choose 2 ≤ r*P.card := by omega
  have sz := Nat.sub_le P.card r
  rcases conic_alternative N odd Q hq P with thin|seed
  · left
    change 4*(N.val+2)≤(P.card-r)^2+8+4*((directions P)ᶜ.card+_) at thin
    exact thin.trans (by gcongr)
  · right
    have b := adjacent_bound seed
    have hc := (show (0:ℝ)≤7/18 by norm_num).trans orderConstant_bounds.1
    refine b.trans (mul_le_mul_of_nonneg_left ?_ hc)
    have charge : (directions P)ᶜ.card+(P.card.choose 2-(P.card-r).choose 2) ≤
        (directions P)ᶜ.card+r*P.card := Nat.add_le_add_left loss _
    gcongr

end

end Green33AffineSecants

#print axioms Green33AffineSecants.adjacent_bound
#print axioms Green33AffineSecants.conic_density_certificate
