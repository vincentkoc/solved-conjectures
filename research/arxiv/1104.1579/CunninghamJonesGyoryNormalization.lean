import CunninghamJonesGyoryArchimedean

/-! Normalize Győry's archimedean absolute value and absolute height.
The zero-height case follows from the product formula and needs no logarithmic-form input. -/
namespace CunninghamChain.JonesUnitEquations
open Finset NumberField Height Real
variable {K : Type} [Field K] [NumberField K]

theorem arch_log_le_height (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  let v:=InfinitePlace.mk σ
  rw [NumberField.logHeight₁_eq]
  have term (w : InfinitePlace K) : 0≤(w.mult:ℝ)*log⁺ (w x) :=
    mul_nonneg (by positivity) posLog_nonneg
  have loc := single_le_sum (f:=fun w : InfinitePlace K=>(w.mult:ℝ)*log⁺ (w x))
    (fun w _=>term w) (mem_univ v)
  have m : (1:ℝ)≤v.mult := by exact_mod_cast (show 1≤v.mult from InfinitePlace.mult_pos)
  have small : log ‖σ x‖≤log⁺ (v x) := le_max_right 0 _
  exact (small.trans (le_mul_of_one_le_left posLog_nonneg m)).trans
    (loc.trans (le_add_of_nonneg_right (finsum_nonneg (fun _=>posLog_nonneg))))

theorem elementary_separation (σ : K →+* ℂ) (u : K) :
    -((totalWeight K:ℝ)*log 2+logHeight₁ u)≤log ‖σ u-1‖ := by
  have b:=arch_log_le_height σ (u-1)⁻¹
  have add:=logHeight₁_sub_le u 1
  rw [logHeight₁_one,add_zero] at add
  rw [map_inv₀,map_sub,map_one,norm_inv,log_inv,logHeight₁_inv] at b
  linarith

/-- Corrected Proposition 5 specialized to α=1, one infinite place, and positive height.
N bounds the printed constant including the generator-height product and the factor 2/log 2. -/
def GyoryInput (σ : K →+* ℂ) (N : ℕ) : Prop :=
  ∀ u : K,∀ hu : u≠0,Units.mk0 u hu∈(finitePlaces K).unit K → u≠1 → 0<logHeight₁ u →
    -(N:ℝ)*max 1 (log (2*(logHeight₁ u/Module.finrank ℚ K)))≤
      ((InfinitePlace.mk σ).mult:ℝ)*log ‖σ u-1‖

theorem arch_input_of_gyory {σ : K →+* ℂ} {N : ℕ} (p : GyoryInput σ N) :
    ArchimedeanInput σ (N+Module.finrank ℚ K) := by
  intro u hu unit ne
  let d:ℝ:=Module.finrank ℚ K
  have d1 : 1≤d := by dsimp [d];exact_mod_cast (show 1≤Module.finrank ℚ K from Module.finrank_pos)
  let a:=log ‖σ u-1‖
  let h:=logHeight₁ u
  have h0 : 0≤h:=zero_le_logHeight₁ _
  have w : (totalWeight K:ℝ)=d := by dsimp [d];rw [NumberField.totalWeight_eq_finrank]
  change -((N+Module.finrank ℚ K:ℕ):ℝ)*max 1 (log (2*h))≤a
  push_cast
  change -((N:ℝ)+d)*max 1 (log (2*h))≤a
  have n0 : 0≤(N:ℝ) := by positivity
  by_cases eq : h=0
  · have e:=elementary_separation σ u
    change -((totalWeight K:ℝ)*log 2+h)≤a at e
    rw [eq,w] at e
    rw [eq,mul_zero,log_zero,max_eq_left (by norm_num : (0:ℝ)≤1),mul_one]
    have l:=log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    nlinarith only [e,n0,mul_nonneg (show 0≤d by linarith) (show 0≤1-log 2 by linarith)]
  · have hp : 0<h := lt_of_le_of_ne h0 (Ne.symm eq)
    have d0 : 0<d := by linarith
    have x:=p u hu unit ne hp
    change -(N:ℝ)*max 1 (log (2*(h/d)))≤_ * a at x
    have lg : log (2*(h/d))≤log (2*h) := log_le_log (by positivity) (by
      apply mul_le_mul_of_nonneg_left (div_le_self h0 d1) (by norm_num))
    have M : 0≤ max 1 (log (2*h)) := (by norm_num : (0:ℝ)≤1).trans (le_max_left ..)
    have m : (1:ℝ)≤(InfinitePlace.mk σ).mult := by
      exact_mod_cast (show 1≤(InfinitePlace.mk σ).mult from InfinitePlace.mult_pos)
    rcases le_total 0 a with ha|ha
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) M).trans ha
    · have t:=mul_le_mul_of_nonpos_right m ha
      nlinarith only [x,t,mul_nonneg n0 (sub_nonneg.mpr (max_le_max_left 1 lg)),mul_nonneg d0.le M]

#print axioms arch_input_of_gyory
end CunninghamChain.JonesUnitEquations
