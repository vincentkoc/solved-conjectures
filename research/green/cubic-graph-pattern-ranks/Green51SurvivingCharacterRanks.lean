import Green51LowRankNeutralDensity
import Green51ReciprocalRelationTests

/-! # only vertical character relations need small image -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green51ReducedTrace Green51TwistedGraphs Green51CompressedCubicRows
open scoped Classical BigOperators Topology

namespace Green51CubicRelationRanks

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem relation_lower {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (r R : ℕ) (D : ℕ → K →ₗ[F] V) (H : K →ₗ[F] (K →ₗ[F] V)) (A B : K →ₗ[F] V)
    (ranks : ∀ l : Module.Dual F V,coefficient B l=0 → (labelSet (scalarMap H l)).card ≤ 2^R)
    {ε : ℝ} (pos : 0 ≤ ε) (neutral : ∀ c : ℕ → K,-ε ≤ shearMean (r+1) c)
    (scale : ((2:ℝ)^R)^(2^(r+1+2))*(4+2*(zeroCost (r+1):ℝ))^2 ≤ ε^(2^(r+1+2))*(Fintype.card K:ℝ)) :
    (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-2*ε ≤ Green51TwistedGraphs.mass (view r D H A B) 0 := by
  apply mass_zero_lower _ (by positivity : 0 ≤ 2*ε)
  intro l
  rw [projected_mean]
  split <;> rename_i eq
  · apply compressed_lower _ _ _ _ pos neutral
    apply le_trans _ scale
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ranks l eq) _
  · linarith

theorem relation_limit (r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)]
    [∀ n,Fintype (K n)] (R m : ℕ → ℕ) (dim : ∀ n,Module.finrank F (K n)=m n)
    (D : ∀ n,ℕ → K n →ₗ[F] V) (H : ∀ n,K n →ₗ[F] (K n →ₗ[F] V)) (A B : ∀ n,K n →ₗ[F] V)
    (ranks : ∀ n (l : Module.Dual F V),coefficient (B n) l=0 → (labelSet (scalarMap (H n) l)).card ≤ 2^(R n))
    (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop,(1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-ε < Green51TwistedGraphs.mass (view r (D n) (H n) (A n) (B n)) 0 := by
  have size (n : ℕ) : Fintype.card (K n)=2^(m n) := by
    rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
  have grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop := by
    apply tendsto_atTop_mono _ gap
    intro n
    rw [size]
    exact (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  have third : 0 < ε/3 := by linarith
  have scales := rank_window (2^(r+3)) ((4+2*(zeroCost (r+1):ℝ))^2) third m R gap
  filter_upwards [scales,negative_eventually (r+1) K grow third] with n budget neutral
  have scaled : ((2:ℝ)^R n)^(2^(r+3))*(4+2*(zeroCost (r+1):ℝ))^2 ≤ (ε/3)^(2^(r+3))*(Fintype.card (K n):ℝ) := by
    simpa only [size,Nat.cast_pow,Nat.cast_ofNat] using budget
  have lower := relation_lower r (R n) (D n) (H n) (A n) (B n) (ranks n) third.le (fun c => (neutral c).le) scaled
  linarith

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.relation_lower
#print axioms Green51CubicRelationRanks.relation_limit
