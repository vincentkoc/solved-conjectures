import RunnerHyperplaneUnion
import RunnerEndpointFrequency

/-! Quantified upper tail and the supercritical endpoint window for distinct runner speeds. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset Filter Topology

noncomputable def farBox (k N H : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (box k N).filter (fun v => deltaTuple (fun i => (v i:ℤ))≤1/2-1/(H:ℝ))

def tailConstant (k : ℕ) : ℕ := (k+2)*2*3^(k+1)*(8*(k+2))^(k+1)

theorem far_count {k N H : ℕ} (hH : 1≤H) :
    (farBox (k+2) N H).card≤tailConstant k*H^(k+1)*N^(k+1) := by
  classical
  let M := 2*(k+2)*H
  have hm : 0<M := by dsimp [M]; positivity
  have hf : farBox (k+2) N H ⊆ relationBoxes (k+2) N M := by
    intro v hv
    obtain ⟨hb,hd⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hb,fun hs => ?_⟩
    have hl := separated_lower (k:=k+1) hm (fun i => (v i:ℤ)) hs
    have ht : (5*((k+1:ℕ)+1:ℝ))/(4*(M:ℝ))<1/(H:ℝ) := by
      have hh : (0:ℝ)<H := by exact_mod_cast hH
      have hM : (0:ℝ)<M := by exact_mod_cast hm
      apply (div_lt_div_iff₀ (by positivity) hh).mpr
      dsimp [M]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hh.le]
    change deltaTuple (fun i => (v i:ℤ))≤1/2-1/(H:ℝ) at hd
    linarith
  apply (card_le_card hf).trans (relation_count_all.trans (le_of_eq ?_))
  have eq : (2*M)*(2*N)=8*(k+2)*H*N := by dsimp [M]; ring
  rw [Nat.mul_assoc _ ((2*M)^(k+1)),← mul_pow,eq]
  simp only [tailConstant,mul_pow]
  ring

theorem window_partition (k N H : ℕ) :
    (distinctPart (upperWindow k N H)).card+(distinctPart (farBox k N H)).card=
      (distinctPart (box k N)).card := by
  classical
  let p (v : Fin k → ℕ) := 1/2-1/(H:ℝ)<deltaTuple (fun i => (v i:ℤ))
  have hn : distinctPart (upperWindow k N H)=(distinctPart (box k N)).filter p := by
    ext v
    simp only [distinctPart,upperWindow,mem_filter,p]
    tauto
  have hf : distinctPart (farBox k N H)=(distinctPart (box k N)).filter (fun v => ¬p v) := by
    ext v
    simp only [distinctPart,farBox,mem_filter,p,not_lt]
    tauto
  rw [hn,hf,card_filter_add_card_filter_not]

theorem far_freq_bound {k N H : ℕ} (hN : 0<N) (hH : 1≤H) :
    ((distinctPart (farBox (k+2) N H)).card:ℝ)/(N:ℝ)^(k+2) ≤
      tailConstant k*((H:ℝ)^(k+1)/N) := by
  have hh := (Finset.card_le_card (show distinctPart (farBox (k+2) N H)⊆farBox (k+2) N H from
    filter_subset _ _)).trans (far_count hH)
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  apply (div_le_iff₀ (pow_pos hn _)).mpr
  calc
    _ ≤ (tailConstant k:ℝ)*H^(k+1)*N^(k+1) := by exact_mod_cast hh
    _ = _ := by rw [pow_succ (N:ℝ) (k+1)]; field_simp

theorem wide_window_limit {k : ℕ} {H : ℕ → ℕ} (hH : ∀ᶠ N in atTop,1≤H N)
    (hsmall : Tendsto (fun N : ℕ => (H N:ℝ)^(k+1)/N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+2) N (H N))).card:ℝ)/
      (distinctPart (box (k+2) N)).card) atTop (𝓝 1) := by
  have hden : Tendsto (fun N : ℕ => ((distinctPart (box (k+2) N)).card:ℝ)/(N:ℝ)^(k+2))
      atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat ((((k+1:ℕ):ℝ)+1)^2))
    filter_upwards [eventually_gt_atTop 0] with N hN using distinct_box_rate hN
  have hfar : Tendsto (fun N : ℕ => ((distinctPart (farBox (k+2) N (H N))).card:ℝ)/(N:ℝ)^(k+2))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (by simpa using hsmall.const_mul (tailConstant k:ℝ))
    filter_upwards [eventually_gt_atTop 0,hH] with N hN hh using far_freq_bound hN hh
  have hfreq := (hden.sub hfar).div hden one_ne_zero
  simp only [sub_zero,div_one] at hfreq
  apply hfreq.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  dsimp
  have hp := window_partition (k+2) N (H N)
  have eq : ((distinctPart (box (k+2) N)).card:ℝ) -
      (distinctPart (farBox (k+2) N (H N))).card=(distinctPart (upperWindow (k+2) N (H N))).card := by
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hp.symm)
  rw [← sub_div,eq]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  field_simp

#print axioms LonelyRunnerConjecture.HalfScale.far_count
#print axioms LonelyRunnerConjecture.HalfScale.wide_window_limit

end LonelyRunnerConjecture.HalfScale
