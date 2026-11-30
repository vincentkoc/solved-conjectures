import Green39DisjointSumPatterns
import Green39FixedPatternInclusion
import Green39SharpAffineHoles

/-! # A uniform factorial bound for the maximum off-diagonal pair count -/

open Finset Real Green39DisjointSumPatterns Green39SparseSumFibres Green39FixedPatternInclusion
open Green39TypicalDifferenceSet Green39SharpAffineHoles Green39CatalogueTails Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39MaximumOffDiagonalSums

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem factorial_tail {k j : ℕ} (fit : k ≤ Fintype.card G) (sq : k^2 ≤ Fintype.card G) (size : 2*j ≤ k) :
    chance (fun A : Finset G => ¬sparse A (2*j)) k ≤ (Fintype.card G:ℝ)/j.factorial := by
  classical
  let N := Fintype.card G
  let I := ((univ : Finset G) ×ˢ (univ : Finset G).powersetCard j).filter fun w => oriented w.1 w.2
  let hit := fun w : G×Finset G => fun A : Finset G => ends w.1 w.2 ⊆ A
  have sub := chance_mono k (P:=fun A : Finset G => ¬sparse A (2*j)) (Q:=fun A => ∃ w ∈ I, hit w A) (by
    intro A bad
    obtain ⟨y,B,hB,ord,inc⟩ := extract bad
    exact ⟨(y,B),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hB⟩,ord⟩,inc⟩)
  have bound (w : G×Finset G) (hw : w∈I) : chance (hit w) k ≤ ((k:ℝ)/N)^(2*j) := by
    obtain ⟨hm,ord⟩ := mem_filter.mp hw
    obtain ⟨_,sz⟩ := mem_powersetCard.mp (mem_product.mp hm).2
    have ec := (ends_card w.1 w.2 ord).trans (congrArg (fun n : ℕ => 2*n) sz)
    have h := pattern_prob (ends w.1 w.2) fit Fintype.card_pos (ec ▸ size)
    rwa [ec] at h
  have count : I.card ≤ N*(N.choose j) := by
    apply (card_filter_le ..).trans
    simp [N,card_powersetCard]
  have np : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  have fac : (0:ℝ)<j.factorial := by exact_mod_cast Nat.factorial_pos j
  have cho : (j.factorial:ℝ)*(N.choose j:ℝ) ≤ (N:ℝ)^j := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N j ▸ Nat.descFactorial_le_pow N j)
  have kp : (k:ℝ)^2 ≤ N := by exact_mod_cast sq
  have loss : (N:ℝ)^j*((k:ℝ)/N)^(2*j) ≤ 1 := by
    rw [pow_mul,←mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [div_pow]
    apply (le_trans _ (le_refl (1:ℝ)))
    calc
      (N:ℝ)*(k^2/(N:ℝ)^2) = (k:ℝ)^2/N := by field_simp
      _ ≤ 1 := (div_le_one np).mpr kp
  calc
    _ ≤ ∑ w ∈ I, chance (hit w) k := sub.trans (chance_catalogue I hit k)
    _ ≤ ∑ _w ∈ I, ((k:ℝ)/N)^(2*j) := sum_le_sum bound
    _ = (I.card:ℝ)*((k:ℝ)/N)^(2*j) := by simp
    _ ≤ ((N:ℝ)*N.choose j)*((k:ℝ)/N)^(2*j) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ fac).mpr
      nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cho
        (show 0≤((k:ℝ)/N)^(2*j) by positivity)) np.le,mul_le_mul_of_nonneg_left loss np.le]

#print axioms factorial_tail

end Green39MaximumOffDiagonalSums
