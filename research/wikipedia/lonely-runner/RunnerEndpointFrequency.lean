import RunnerEndpointWindow

/-! The fraction of distinct speed tuples in a neighborhood below the critical scale. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Filter Topology

theorem window_rate {k N H : ℕ} (hk : 1≤k) (hN : 0<N) (hH : 3≤H) :
    |((distinctPart (upperWindow (k+1) N H)).card:ℝ)/(N:ℝ)^(k+1)-
      1/((2:ℝ)^(k+1)-1)| ≤
      (2*(2:ℝ)^(k+1)*(k+1)/(2^(k+1)-1)+(k+1)^2)/(N:ℝ)+
      (3*(k+1)*24^k)*((N:ℝ)/(H:ℝ)^k) := by
  let c : ℝ := 2^(k+1)-1
  have hc : 0<c := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hh : (0:ℝ)<H := by exact_mod_cast (by omega : 0<H)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hN
  let b : ℝ := (distinctPart (upperWindow (k+1) N H)).card
  have old := window_error (N:=N) hk hH
  push_cast at old
  change |c*b-(N:ℝ)^(k+1)|≤_ at old
  change |b/(N:ℝ)^(k+1)-1/c|≤_
  have eq : b/(N:ℝ)^(k+1)-1/c=(c*b-(N:ℝ)^(k+1))/(c*(N:ℝ)^(k+1)) := by
    field_simp
  rw [eq,abs_div,abs_of_pos (mul_pos hc (pow_pos hn _)),div_le_iff₀ (mul_pos hc (pow_pos hn _))]
  apply old.trans
  change 2*2^(k+1)*(k+1)*(N:ℝ)^k+c*((k+1)^2*(N:ℝ)^k+
    (k+1)*N*(2*N+1)*(24*N)^k/(H:ℝ)^k) ≤
    ((2*2^(k+1)*(k+1)/c+(k+1)^2)/(N:ℝ)+(3*(k+1)*24^k)*((N:ℝ)/(H:ℝ)^k))*
      (c*(N:ℝ)^(k+1))
  have hb : 2*(N:ℝ)+1≤3*N := by linarith
  calc
    _ ≤ 2*2^(k+1)*(k+1)*(N:ℝ)^k+c*((k+1)^2*(N:ℝ)^k+
      (k+1)*N*(3*N)*(24*N)^k/(H:ℝ)^k) := by gcongr
    _ = _ := by rw [mul_pow,pow_succ (N:ℝ)]; field_simp; ring

theorem window_box_limit {k : ℕ} (hk : 1≤k) {H : ℕ → ℕ} (hH : ∀ᶠ N in atTop,3≤H N)
    (hsmall : Tendsto (fun N : ℕ => (N:ℝ)/(H N:ℝ)^k) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+1) N (H N))).card:ℝ)/(N:ℝ)^(k+1))
      atTop (𝓝 (1/((2:ℝ)^(k+1)-1))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := tendsto_const_div_atTop_nhds_zero_nat
    (2*(2:ℝ)^(k+1)*(k+1)/(2^(k+1)-1)+(k+1)^2)
  have h₂ := hsmall.const_mul (3*((k:ℝ)+1)*24^k)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h₁.add h₂)
  filter_upwards [eventually_gt_atTop 0,hH] with N hN hh
  exact window_rate hk hN hh

theorem distinct_box_rate {k N : ℕ} (hN : 0<N) :
    |((distinctPart (box (k+1) N)).card:ℝ)/(N:ℝ)^(k+1)-1| ≤ ((k:ℝ)+1)^2/N := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have lo := distinct_loss (k:=k) (N:=N) (Finset.Subset.rfl (s:=box (k+1) N))
  have hi : (distinctPart (box (k+1) N)).card≤(box (k+1) N).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [box_card] at lo hi
  have hl : (N:ℝ)^(k+1)≤(distinctPart (box (k+1) N)).card+((k:ℝ)+1)^2*N^k := by exact_mod_cast lo
  have hu : ((distinctPart (box (k+1) N)).card:ℝ)≤(N:ℝ)^(k+1) := by exact_mod_cast hi
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one (pow_pos hn _)).mpr hu))]
  rw [neg_sub,sub_le_iff_le_add]
  field_simp
  rw [pow_succ] at hl ⊢
  nlinarith [mul_le_mul_of_nonneg_right hl hn.le]

theorem distinct_window_limit {k : ℕ} (hk : 1≤k) {H : ℕ → ℕ} (hH : ∀ᶠ N in atTop,3≤H N)
    (hsmall : Tendsto (fun N : ℕ => (N:ℝ)/(H N:ℝ)^k) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((distinctPart (upperWindow (k+1) N (H N))).card:ℝ)/
      (distinctPart (box (k+1) N)).card) atTop (𝓝 (1/((2:ℝ)^(k+1)-1))) := by
  have hden : Tendsto (fun N : ℕ => ((distinctPart (box (k+1) N)).card:ℝ)/(N:ℝ)^(k+1))
      atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (((k:ℝ)+1)^2))
    filter_upwards [eventually_gt_atTop 0] with N hN using distinct_box_rate hN
  have h := (window_box_limit hk hH hsmall).div hden one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  dsimp
  field_simp

#print axioms LonelyRunnerConjecture.HalfScale.window_rate
#print axioms LonelyRunnerConjecture.HalfScale.distinct_window_limit

end LonelyRunnerConjecture.HalfScale
