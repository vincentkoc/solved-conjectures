import Green51NeutralCubicRelationMass
import Green51SurvivingCharacterRanks

/-! # all character means for additive perturbations of pure cubics -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51CompressedCubicRows Green51TwistedGraphs Green51ReducedTrace
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {K V : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
variable [AddCommGroup V] [Module F V]

noncomputable def signal (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (p : K×K) : V :=
  H p.1 (p.1⁻¹^3)+B p.2

noncomputable def mode (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (l : Module.Dual F V) : ℝ :=
  if coefficient B l=0 then 1/(2:ℝ)^Module.finrank F (scalarMap H l).range else 0

theorem signal_coefficient (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (l : Module.Dual F V) :
    ((∑ p : K×K,sign (l (signal H B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ) =
      if coefficient B l=0 then compressedMean 0 0 (scalarMap H l) 0 else 0 := by
  have eq : view 0 0 H 0 B=signal H B := by
    funext p
    simp [view,signal,series]
  have zero : coefficient (0 : K →ₗ[F] V) l=0 := by simp [Green51TwistedGraphs.coefficient]
  have fn : (fun _ : ℕ => (0:K))=(0 : ℕ → K) := funext (fun _ => rfl)
  rw [←eq]
  simpa only [Pi.zero_apply,zero,fn] using projected_mean 0 (0 : ℕ → K →ₗ[F] V) H 0 B l

theorem mode_error (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (l : Module.Dual F V)
    (R : ℕ) (ranks : coefficient B l=0 → (labelSet (scalarMap H l)).card ≤ 2^R)
    {ε : ℝ} (pos : 0 ≤ ε) (scale : ((2:ℝ)^R)^8*(4+2*(zeroCost 1:ℝ))^2 ≤ ε^8*(Fintype.card K:ℝ)) :
    |((∑ p : K×K,sign (l (signal H B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ)-mode H B l| ≤ ε := by
  rw [signal_coefficient,mode]
  by_cases rel : coefficient B l=0
  · simp only [if_pos rel]
    apply compressed_distance _ pos
    apply le_trans _ scale
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ranks rel) _
  · simpa [rel] using pos

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.signal_coefficient
#print axioms Green51CubicRelationRanks.mode_error
