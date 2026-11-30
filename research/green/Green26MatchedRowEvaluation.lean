import Green26SecondEnergySupport

/-! # Coordinate formulas relative to a support matching -/

open Finset Green26TernaryDifferenceWeights Green26RowKernelGeometry Green26TernarySupportMatching
  Green26MixedCubeEnergy Green26SecondEnergySupport
open scoped Classical

namespace Green26MatchedRowEvaluation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def permute (σ : Equiv.Perm ι) : (ι → F) ≃ (ι → F) := σ.arrowCongr (Equiv.refl F)

theorem row (L : Frame ι) (σ : Equiv.Perm ι) (v : ι → F) (r : ι) :
    L (permute σ v) r = ∑ j, entry L r (σ j) * v j := by
  have h := congrFun (L.toLinearMap.toMatrix'_mulVec (permute σ v)) r
  calc
    _ = ∑ t, entry L r t * permute σ v t := h.symm
    _ = _ := by
      rw [← Equiv.sum_comp σ (fun t => entry L r t * permute σ v t)]
      simp [permute,Equiv.arrowCongr]

omit [DecidableEq ι] in
theorem weight_permute (σ : Equiv.Perm ι) (v : ι → F) : weight (permute σ v) = weight v :=
  σ.symm.prod_comp (fun i => digit (v i))

theorem digit_mul {c : F} (hc : c ≠ 0) (t : F) : digit (c*t) = digit t := by
  simp [digit,hc]

theorem row_single (L : Frame ι) (σ : Equiv.Perm ι) (v : ι → F) (r : ι)
    (h : ∀ j, r ≠ j → entry L r (σ j) = 0) :
    L (permute σ v) r = entry L r (σ r) * v r := by
  rw [row]
  apply sum_eq_single r
  · intro j _ hj
    simp [h j hj.symm]
  · simp

theorem row_double (L : Frame ι) (σ : Equiv.Perm ι) (v : ι → F) {r j : ι} (hrj : r ≠ j)
    (h : ∀ b, r ≠ b → j ≠ b → entry L r (σ b) = 0) :
    L (permute σ v) r = entry L r (σ r) * v r + entry L r (σ j) * v j := by
  rw [row,← Finset.add_sum_erase _ _ (mem_univ r)]
  congr 1
  apply sum_eq_single j
  · intro b hb hbj
    simp [h b (mem_erase.mp hb).1.symm hbj.symm]
  · simp [hrj.symm]

theorem monomial_energy {L : Frame ι} (hL : Monomial L) :
    energy L = 6 ^ Fintype.card ι := by
  obtain ⟨σ,hσ,h⟩ := hL
  unfold energy
  rw [← (permute σ).sum_comp (fun v => weight v * weight (L v))]
  calc
    _ = ∑ v : ι → F, (weight v)^2 := by
      apply sum_congr rfl
      intro v _
      rw [weight_permute,pow_two]
      congr 1
      unfold weight
      apply prod_congr rfl
      intro r _
      rw [row_single L σ v r (h r),digit_mul (hσ r)]
    _ = _ := by convert! square_total (ι := ι)

end Green26MatchedRowEvaluation

#print axioms Green26MatchedRowEvaluation.row
#print axioms Green26MatchedRowEvaluation.weight_permute
#print axioms Green26MatchedRowEvaluation.digit_mul
#print axioms Green26MatchedRowEvaluation.row_single
#print axioms Green26MatchedRowEvaluation.row_double
#print axioms Green26MatchedRowEvaluation.monomial_energy
