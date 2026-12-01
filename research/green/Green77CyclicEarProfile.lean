import Green77EarChordIdentity
import Green77EarProductMeans

/-! A finite area profile that retains the second moment of turns and
applies to arbitrary orders of the vertices. -/

open Finset Green77EarChordIdentity Green77EarProductMeans Green77ChordTurnPerimeter
open scoped EuclideanGeometry

namespace Green77CyclicEarProfile

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem complement (s : ι → ℝ) :
    mean (fun i => 1-(s i)^2/4)=1-mean (fun i => (s i)^2)/4 := by
  have hn : (Fintype.card ι:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← sum_div]
  field_simp

theorem ordered (σ : Equiv.Perm ι) (p : ι → ℝ²) (regular : ∀ i,edge σ p i≠0) :
    ∃ i, (2*area σ p i)^2 ≤ (mean (fun j => ‖edge σ p j‖))^4*(mean (turn σ p))^2*
      (1-mean (fun j => (turn σ p j)^2)/4) := by
  obtain ⟨i,_,min⟩ := exists_min_image (univ : Finset ι) (area σ p) univ_nonempty
  have nonneg (j : ι) : 0≤area σ p j := abs_nonneg _
  have short (j : ι) : turn σ p j ≤ 2 := calc
    _ ≤ ‖dir σ p (σ.symm j)‖+‖dir σ p j‖ := norm_sub_le _ _
    _ = 2 := by norm_num [dir,NormedSpace.norm_normalize,regular]
  have hv (j : ι) : 0≤1-(turn σ p j)^2/4 := by
    have ht : 0 ≤ turn σ p j := norm_nonneg _
    nlinarith only [sq_le_sq' (by linarith : -(2:ℝ)≤turn σ p j) (short j)]
  have h := seven_factors σ.symm (fun j => ‖edge σ p j‖) (turn σ p)
    (fun j => 1-(turn σ p j)^2/4) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hv
    ((2*area σ p i)^2) (sq_nonneg _) (fun j => by
      rw [← squared σ p regular j]
      exact pow_le_pow_left₀ (by positivity [nonneg i]) (by linarith only [min j (mem_univ j)]) 2)
  exact ⟨i,by rwa [complement] at h⟩

end Green77CyclicEarProfile
