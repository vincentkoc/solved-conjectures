import Green51MatchingDeletionGirth
import Green51RoundedDeletionRank

/-! # Two popular coordinates throughout the matching-frequency density range -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51Hyperplane Green50Downsets Green51PopularLayers Module
open scoped Classical Topology Pointwise
namespace Green51TwoPopular

theorem threshold_nonneg (s : ℕ) : 0≤threshold (2*s) := by
  simp only [threshold,Nat.mul_div_cancel_left _ (by decide : 0<2),sub_nonneg,halfLayer]
  rw [div_le_iff₀ (by positivity)]
  have h : (((2*s).choose s):ℝ)≤(2:ℝ)^(2*s) := by exact_mod_cast Nat.choose_le_two_pow (2*s) s
  linarith only [h]

theorem sparse_moving {ε η : ℕ→ℝ} {a c : ℝ}
    (np : ∀ᶠ n in atTop,0≤η n)
    (loss : Tendsto (fun n : ℕ => sqrt (n:ℝ)*ε n) atTop (𝓝 c))
    (pop : Tendsto (fun n : ℕ => (n:ℝ)*sqrt (n:ℝ)*η n) atTop (𝓝 a))
    (margin : (c+(542/818:ℝ)*a/2)*sqrt (542/818:ℝ)<1/sqrt (2*π)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n),1/2-ε n≤(A.dens:ℝ) →
      ∃ H : Submodule F (Cube n),n≤finrank F H+2 ∧ ∀ z∈H,
        η n<((representatives A z).card:ℝ)/(2:ℝ)^n := by
  filter_upwards [np,(erasure_limit loss pop).eventually_lt_const margin] with n non small A ha
  let s := halfLength n
  let j := 2*s+1
  have p : 0<sqrt (j:ℝ) := sqrt_pos.mpr (by exact_mod_cast (show 0<j by dsimp [j];omega))
  have bound := (lt_div_iff₀ p).mpr small
  have strict := bound.trans (Green51CriticalWindow.past_odd_layer s j le_rfl)
  have gap : threshold (2*s)+((2*s+2:ℕ):ℝ)*η n/2<(A.dens:ℝ) := by
    simp only [threshold,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    change ε n+((2*s+2:ℕ):ℝ)*η n/2<halfLayer s at strict
    linarith only [ha,strict]
  apply deletion_kernel non (rounded_rank n) A _ gap
  have two : (2:ℝ)≤((2*s+2:ℕ):ℝ) := by exact_mod_cast (show 2≤2*s+2 by omega)
  linarith only [mul_le_mul_of_nonneg_right two non,threshold_nonneg s,gap]

theorem sparse_fixed {a c : ℝ} (ap : 0≤a)
    (margin : (c+(542/818:ℝ)*a/2)*sqrt (542/818:ℝ)<1/sqrt (2*π)) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n),1/2-c/sqrt (n:ℝ)≤(A.dens:ℝ) →
      ∃ H : Submodule F (Cube n), n≤finrank F H+2 ∧ ∀ z∈H,
        a/((n:ℝ)*sqrt (n:ℝ))<((representatives A z).card:ℝ)/(2:ℝ)^n := by
  apply sparse_moving (.of_forall (fun _ => by positivity)) _ _ margin
  · apply (tendsto_const_nhds (x:=c)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have sp : 0<sqrt (n:ℝ) := sqrt_pos.mpr (by positivity)
    field_simp
  · apply (tendsto_const_nhds (x:=a)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have sp : 0<sqrt (n:ℝ) := sqrt_pos.mpr (by positivity)
    have nn : (n:ℝ)≠0 := by positivity
    field_simp

end Green51TwoPopular

#print axioms Green51TwoPopular.threshold_nonneg
#print axioms Green51TwoPopular.sparse_moving
#print axioms Green51TwoPopular.sparse_fixed
