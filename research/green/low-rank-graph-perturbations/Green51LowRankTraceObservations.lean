import Green51CompressedScalarMean
import Green51CubicShearCompressionRank
import Green51FrobeniusModelDensity

/-! # A neutral observation for cubics perturbed through a small image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReducedTrace Green51TwistedGraphs
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K V : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [AddCommGroup V] [Module F V]

noncomputable def view (r : ℕ) (D : ℕ → K →ₗ[F] V) (H : K →ₗ[F] (K →ₗ[F] V))
    (A B : K →ₗ[F] V) (p : K×K) : V :=
  series (r+1) D p.1+H p.1 (p.1⁻¹^3)+A p.1⁻¹+B p.2

theorem projected_sign (r : ℕ) (D : ℕ → K →ₗ[F] V) (H : K →ₗ[F] (K →ₗ[F] V))
    (A B : K →ₗ[F] V) (l : Module.Dual F V) (x y : K) :
    sign (l (view r D H A B (x,y))) =
      additive (tower (r+1) (fun j => Green51TwistedGraphs.coefficient (D j) l) x+
        phase (scalarMap H l x) (Green51TwistedGraphs.coefficient A l) x)*
      additive (Green51TwistedGraphs.coefficient B l*y) := by
  unfold view
  simp only [map_add,series_projection,scalar_eval,coefficient_eval A,coefficient_eval B]
  simp only [phase,additive,map_add,sign_sum]
  ring

theorem projected_mean (r : ℕ) (D : ℕ → K →ₗ[F] V) (H : K →ₗ[F] (K →ₗ[F] V))
    (A B : K →ₗ[F] V) (l : Module.Dual F V) :
    ((∑ p : K×K,sign (l (view r D H A B p)):ℤ):ℝ)/(Fintype.card (K×K):ℝ) =
    if Green51TwistedGraphs.coefficient B l=0 then
      compressedMean r (fun j => Green51TwistedGraphs.coefficient (D j) l) (scalarMap H l)
        (Green51TwistedGraphs.coefficient A l) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [projected_sign,←mul_sum,orthogonal,←sum_mul,Fintype.card_prod,Nat.cast_mul,Int.cast_mul]
  by_cases h : Green51TwistedGraphs.coefficient B l=0
  · simp only [h,ite_true,Int.cast_natCast,compressedMean]
    have q : (Fintype.card K:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [q] <;> ring
  · simp [h]

theorem vector_lower {U : Type*} [AddCommGroup U] [Module F U] [Fintype V] [Fintype (Module.Dual F V)]
    (r : ℕ) (D : ℕ → K →ₗ[F] V) (L : K →ₗ[F] U) (J : U →ₗ[F] (K →ₗ[F] V)) (A B : K →ₗ[F] V)
    {ε : ℝ} (pos : 0 ≤ ε) (neutral : ∀ c : ℕ → K,-ε ≤ shearMean (r+1) c)
    (scale : ((2:ℝ)^Module.finrank F L.range)^(2^(r+1+2))*(4+2*(zeroCost (r+1):ℝ))^2 ≤
      ε^(2^(r+1+2))*(Fintype.card K:ℝ)) :
    (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-2*ε ≤ Green51TwistedGraphs.mass (view r D (J.comp L) A B) 0 := by
  apply mass_zero_lower _ (by positivity : 0 ≤ 2*ε)
  intro l
  rw [projected_mean]
  split
  · apply compressed_lower _ _ _ _ pos neutral
    apply le_trans _ scale
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast factor_label_bound L J l) _
  · linarith

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.projected_sign
#print axioms Green51CompressedCubicRows.projected_mean
#print axioms Green51CompressedCubicRows.vector_lower
