import RunnerKernelMoments
import RunnerChordDistance

/-! A quantitative antipodal time when the speed vector has no short integer relation. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset MeasureTheory

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

theorem weight_continuous {k : ℕ} (v : Fin k → ℤ) (M : ℕ) : Continuous (weight v M) := by
  unfold weight poly
  fun_prop

theorem scaled_cost {M : ℕ} (hM : 1≤M) : (M:ℝ)^2*cost M ≤ 24*mass M := by
  have h₁ := mul_le_mul_of_nonneg_left (chord_energy M) (sq_nonneg (M:ℝ))
  have h₂ := plateau_energy M
  change (M:ℝ)^2*cost M ≤ _ at h₁
  change (M:ℝ)^3≤8*mass M at h₂
  have h := mul_nonneg (sq_nonneg (M:ℝ)) (sub_nonneg.mpr (show (1:ℝ)≤M by exact_mod_cast hM))
  nlinarith

theorem small_chords {k M : ℕ} (hM : 1≤M) (v : Fin (k+1) → ℤ) (hf : separated v M) :
    ∃ t : Circle, (M:ℝ)^2*(∑ i,‖1+fourier (v i) t‖^2)<25*((k:ℝ)+1) := by
  classical
  let μ : Measure Circle := AddCircle.haarAddCircle
  have wc := weight_continuous v M
  have wi : Integrable (weight v M) μ := wc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ci (i) : Integrable (fun t : Circle => ‖1+fourier (v i) t‖^2*weight v M t) μ :=
    ((continuous_const.add (fourier (v i)).continuous).norm.pow 2 |>.mul wc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have wpos (t : Circle) : 0≤weight v M t := prod_nonneg (fun _ _ => sq_nonneg _)
  by_contra! hn
  have mono (t : Circle) : 25*((k:ℝ)+1)*weight v M t ≤
      (M:ℝ)^2*(∑ i,‖1+fourier (v i) t‖^2*weight v M t) := by
    rw [← sum_mul,mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hn t) (wpos t)
  have hm := integral_mono (wi.const_mul (25*((k:ℝ)+1)))
    ((integrable_finsetSum univ (fun i _ => ci i)).const_mul ((M:ℝ)^2)) mono
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => ci i)] at hm
  change 25*((k:ℝ)+1)*(∫ t : Circle, weight v M t ∂AddCircle.haarAddCircle) ≤
    (M:ℝ)^2*∑ i, (∫ t : Circle, ‖1+fourier (v i) t‖^2*weight v M t ∂AddCircle.haarAddCircle) at hm
  simp only [weight_mass v hf,weight_chord v hf,Nat.add_sub_cancel,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hm
  have hp : 0 < mass M := by
    have h := plateau_energy M
    change (M:ℝ)^3≤8*mass M at h
    have hp : (0:ℝ)<M := by exact_mod_cast hM
    linarith [lt_of_lt_of_le (pow_pos hp 3) h]
  have h₁ := mul_le_mul_of_nonneg_right (scaled_cost hM)
    (show 0≤((k:ℝ)+1)*(mass M)^k by positivity)
  have h₂ : 0<((k:ℝ)+1)*mass M*(mass M)^k := by positivity
  rw [pow_succ] at hm
  nlinarith only [hm,h₁,h₂]

theorem separated_lower {k M : ℕ} (hM : 1≤M) (v : Fin (k+1) → ℤ) (hf : separated v M) :
    1/2-5*((k:ℝ)+1)/(4*M) ≤ deltaTuple v := by
  obtain ⟨t,ht⟩ := small_chords hM v hf
  apply candidate_le (by omega) v t
  intro i
  have hi : ‖1+fourier (v i) t‖^2 ≤ ∑ j,‖1+fourier (v j) t‖^2 :=
    single_le_sum (fun j _ => sq_nonneg ‖1+fourier (v j) t‖) (mem_univ i)
  have hb := (mul_le_mul_of_nonneg_left hi (sq_nonneg (M:ℝ))).trans_lt ht
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  have hc : M*‖1+fourier (v i) t‖<5*((k:ℝ)+1) := by
    by_contra! hn
    have hs := pow_le_pow_left₀ (show 0≤5*((k:ℝ)+1) by positivity) hn 2
    nlinarith [sq_nonneg (k:ℝ),(Nat.cast_nonneg k : 0≤(k:ℝ))]
  have hch := mul_le_mul_of_nonneg_left (half_chord t (v i)) hm.le
  apply sub_le_comm.mpr
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hch,hc]

#print axioms LonelyRunnerConjecture.HalfScale.small_chords
#print axioms LonelyRunnerConjecture.HalfScale.separated_lower

end LonelyRunnerConjecture.HalfScale
