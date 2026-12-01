import Green51LowRankTraceObservations
import Green51AdditivePerturbationWindow

/-! # A growing compression rank for neutral sums -/

open scoped Pointwise

open Filter Green51FibreBalance Green51ReducedTrace
open scoped Classical Topology

namespace Green51CompressedCubicRows

theorem limit_lower {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]
    (r : ℕ) (K U : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)]
    [∀ n,Fintype (K n)] [∀ n,AddCommGroup (U n)] [∀ n,Module F (U n)]
    (m : ℕ → ℕ) (dim : ∀ n, Module.finrank F (K n)=m n)
    (D : ∀ n,ℕ → K n →ₗ[F] V) (L : ∀ n,K n →ₗ[F] U n)
    (J : ∀ n,U n →ₗ[F] (K n →ₗ[F] V)) (A B : ∀ n,K n →ₗ[F] V)
    (gap : Tendsto (fun n => m n-Module.finrank F (L n).range*2^(r+1+2)) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop,
      (1:ℝ)/(Fintype.card (Module.Dual F V):ℝ)-ε <
        Green51TwistedGraphs.mass (view r (D n) ((J n).comp (L n)) (A n) (B n)) 0 := by
  have size (n : ℕ) : Fintype.card (K n)=2^(m n) := by
    rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
  have grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop := by
    rw [tendsto_atTop]
    intro a
    filter_upwards [gap.eventually_ge_atTop a] with n h
    rw [size]
    exact h.trans ((Nat.sub_le _ _).trans (le_of_lt Nat.lt_two_pow_self))
  have third : 0 < ε/3 := by linarith
  have scales := rank_window (2^(r+1+2)) ((4+2*(zeroCost (r+1):ℝ))^2) third m
    (fun n => Module.finrank F (L n).range) gap
  filter_upwards [scales,negative_eventually (r+1) K grow third] with n budget neutral
  have scaled : ((2:ℝ)^Module.finrank F (L n).range)^(2^(r+1+2))*(4+2*(zeroCost (r+1):ℝ))^2 ≤
      (ε/3)^(2^(r+1+2))*(Fintype.card (K n):ℝ) := by simpa only [size,Nat.cast_pow,Nat.cast_ofNat] using budget
  have lower := vector_lower r (D n) (L n) (J n) (A n) (B n) third.le (fun c => (neutral c).le) scaled
  linarith

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.limit_lower
