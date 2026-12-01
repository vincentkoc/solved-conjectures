import Green51CubicMembershipFrequencies
import Green51ReciprocalSubsetProfile

/-! # joint membership-pattern law for actual binary cubic graph sumsets -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51TwistedGraphs Green51QuarticGraphs Green51CompressedCubicRows
open scoped Classical BigOperators Topology

namespace Green51CubicRelationRanks

theorem original_patterns (I : Type*) [Fintype I] (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]
    (u z : ∀ n,I → K n) (L : ∀ n,K n →ₗ[F] (I → K n)) (R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (nu : ∀ n i,u n i≠0)
    (small : ∀ n,respects (u n) (L n) (R n)) (gap : Tendsto (fun n => m n-R n*8) atTop atTop)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop,∀ w : I → F,
      |frequency (fun i => shear (u n i) (coord (L n) i) (z n i)) w-
       explicitProfile (u n) (L n) (w-parityVector (K n) I)| < ε := by
  classical
  let V := I → F
  let _ : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have half : 0 < ε/2 := by positivity
  have probs := profile_limit (V := V) K (fun n => (forms (u n)).comp (L n)) (fun n => rightMap (u n) 0 0)
    R m dim (fun n => relation_labels _ _ _ _ _ (small n)) gap half
  have pred : Tendsto (fun n => Fintype.card (K n)-1) atTop atTop := by
    rw [tendsto_atTop]
    intro a
    filter_upwards [gap.eventually_ge_atTop (a+1)] with n hn
    rw [Module.card_eq_pow_finrank (K := F),dim n,ZMod.card]
    have power := Nat.lt_two_pow_self (n := m n)
    omega
  have lost := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp pred
  filter_upwards [probs,lost.eventually_lt_const half] with n hn loss w
  have qp : 1 ≤ Fintype.card (K n) := Fintype.card_pos
  change 1/((Fintype.card (K n)-1:ℕ):ℝ) < ε/2 at loss
  rw [Nat.cast_sub qp,Nat.cast_one] at loss
  have p := hn (w-parityVector (K n) I)
  rw [profile_formula] at p
  have h := frequency_error (u n) (z n) (L n) (nu n) w
  exact (abs_sub_le _ _ _).trans_lt (by linarith only [p,h,loss])

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.original_patterns
