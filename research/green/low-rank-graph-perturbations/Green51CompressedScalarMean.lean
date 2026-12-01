import Green51CompressedLabelBounds

/-! # A lower bound for the signed mean with a variable reciprocal coefficient -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReducedTrace Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem neutral_label (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) :
    labelMean r c L 0 0=(cellSum L (fun x : K => additive (tower (r+1) c x)) 0:ℝ)/(Fintype.card K:ℝ) := by
  simp [labelMean,phase,additive,sign_zero]

theorem compressed_lower (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b : K)
    {ε : ℝ} (pos : 0 ≤ ε) (neutral : ∀ c' : ℕ → K,-ε ≤ shearMean (r+1) c')
    (scale : ((labelSet L).card:ℝ)^(2^(r+1+2))*(4+2*(zeroCost (r+1):ℝ))^2 ≤
      ε^(2^(r+1+2))*(Fintype.card K:ℝ)) : -(2*ε) ≤ compressedMean r c L b := by
  classical
  let S := labelSet L
  let N : ℝ := S.card
  have number : 0 < N := by dsimp [N,S]; exact_mod_cast card_pos.mpr ⟨0,label_nonempty L⟩
  have quotient : 0 ≤ ε/N := div_nonneg pos number.le
  have each (y : K) : -(ε/N)+(if y=0 then -ε else 0) ≤ labelMean r c L b y := by
    by_cases ac : y≠0 ∨ b≠0
    · have bound := active_label_small r c L b y ac pos scale
      have lc : -(ε/N) ≤ labelMean r c L b y := (abs_le.mp bound).1
      split <;> linarith
    · push_neg at ac
      obtain ⟨rfl,rfl⟩ := ac
      rw [if_pos rfl,neutral_label]
      linarith only [quotient,neutral_fibre r c L neutral]
  rw [sum_labels]
  apply le_trans _ (sum_le_sum (s := S) (fun y _ => each y))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',if_pos (label_nonempty L)]
  change -(2*ε) ≤ N*-(ε/N)+ -ε
  field_simp [number.ne']
  ring_nf
  rfl

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.neutral_label
#print axioms Green51CompressedCubicRows.compressed_lower
