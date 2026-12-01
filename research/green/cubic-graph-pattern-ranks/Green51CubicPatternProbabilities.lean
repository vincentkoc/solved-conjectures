import Green51CubicCharacterProfile
import Green51PolynomialObservationCells

/-! # uniform pattern probabilities from the ranks of all active relations -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs Green51CompressedCubicRows
open scoped Classical BigOperators Topology

namespace Green51CubicRelationRanks

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

noncomputable def profile {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (v : V) : ℝ :=
  (∑ l : Module.Dual F V,(sign (l v):ℝ)*mode H B l)/(Fintype.card (Module.Dual F V):ℝ)

theorem profile_error {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]
    (H : K →ₗ[F] (K →ₗ[F] V)) (B : K →ₗ[F] V) (v : V)
    (R : ℕ) (ranks : ∀ l : Module.Dual F V,coefficient B l=0 → (labelSet (scalarMap H l)).card ≤ 2^R)
    {ε : ℝ} (pos : 0 ≤ ε) (scale : ((2:ℝ)^R)^8*(4+2*(Green51CompressedCubicRows.zeroCost 1:ℝ))^2 ≤ ε^8*(Fintype.card K:ℝ)) :
    |Green51TwistedGraphs.mass (signal H B) v-profile H B v| ≤ ε := by
  classical
  rw [cell_projection,profile,←sub_div,←sum_sub_distrib,abs_div]
  have count : 0 < (Fintype.card (Module.Dual F V):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [abs_of_pos count,div_le_iff₀ count]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _l : Module.Dual F V,ε := by
         apply sum_le_sum
         intro l _
         rw [←mul_sub,abs_mul,Green51ReciprocalCubes.sign_abs,one_mul]
         exact mode_error H B l R (ranks l) pos scale
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem profile_limit (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)]
    (H : ∀ n,K n →ₗ[F] (K n →ₗ[F] V)) (B : ∀ n,K n →ₗ[F] V) (R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n)
    (ranks : ∀ n (l : Module.Dual F V),coefficient (B n) l=0 → (labelSet (scalarMap (H n) l)).card ≤ 2^(R n))
    (gap : Tendsto (fun n => m n-R n*8) atTop atTop) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop,∀ v : V,|Green51TwistedGraphs.mass (signal (H n) (B n)) v-profile (H n) (B n) v| ≤ ε := by
  filter_upwards [rank_window 8 ((4+2*(Green51CompressedCubicRows.zeroCost 1:ℝ))^2) pos m R gap] with n scale v
  apply profile_error _ _ _ (R n) (ranks n) pos.le
  rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  exact scale

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.profile_error
#print axioms Green51CubicRelationRanks.profile_limit
