import Green77ChordTurnPerimeter
import Green77EarProductMeans

/-! For a polygon in the closed unit ball the chord-turn deficit controls
the squared distances from its vertices to their unit turning normals. -/

open Finset Green77ChordTurnPerimeter Green77EarProductMeans NormedSpace
open scoped RealInnerProductSpace

namespace Green77TurnDeficit

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_distance (x h : E) (hx : ‖x‖ ≤ 1) :
    ‖h‖ * ‖x-normalize h‖^2 ≤ 2*(‖h‖-⟪x,h⟫) := by
  by_cases hz : h=0
  · simp [hz]
  · have hu := norm_normalize hz
    have hinner : ‖h‖ * ⟪x,normalize h⟫ = ⟪x,h⟫ := by
      rw [← real_inner_smul_right, norm_smul_normalize]
    rw [norm_sub_sq_real,hu]
    have h1 : ‖x‖^2 ≤ 1 := by nlinarith only [sq_le_sq' (by linarith [norm_nonneg x] : -(1:ℝ)≤‖x‖) hx]
    nlinarith only [hinner,mul_nonneg (norm_nonneg h) (sub_nonneg.mpr h1)]

theorem alignment (σ : Equiv.Perm ι) (p : ι → E) (bound : ∀ i,‖p i‖≤1) :
    ∑ i, turn σ p i * ‖p i-normalize (dir σ p (σ.symm i)-dir σ p i)‖^2 ≤
      2*((∑ i,turn σ p i)-∑ i,‖edge σ p i‖) := by
  rw [length_identity,← sum_sub_distrib,mul_sum]
  exact sum_le_sum (fun i _ => weighted_distance _ _ (bound i))

noncomputable def variance [Nonempty ι] (s : ι → ℝ) := mean (fun i => (s i-mean s)^2)

theorem second_moment [Nonempty ι] (s : ι → ℝ) :
    mean (fun i => s i^2) = (mean s)^2 + variance s := by
  have h (i : ι) : (s i-mean s)^2 = s i^2 - s i*(2*mean s)+(mean s)^2 := by ring
  have hn : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  change _ = _ + (∑ i,(s i-mean s)^2)/(Fintype.card ι:ℝ)
  simp only [h,sum_add_distrib,sum_sub_distrib,← sum_mul,
    sum_const,card_univ,nsmul_eq_mul]
  unfold mean
  field_simp [hn]
  ring

end Green77TurnDeficit
