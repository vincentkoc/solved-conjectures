import ThetaHardyEndpointRows

/-! A cutoff at numerator K costs at most 4b/(K+1) in the b-th reciprocal row. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointNumerators
open ThetaUniformWindows ThetaRowCorrelations ThetaHardyEndpointRows ThetaProfiniteUnits

theorem weighted_suffix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : Antitone w)
    (K : ℕ) {D : ℝ} (h : ∀ j, ‖(∑ i ∈ range (K+j),f i) - ∑ i ∈ range K,f i‖ ≤ D) (j : ℕ) :
    ‖(∑ i ∈ range (K+j),w i • f i) - ∑ i ∈ range K,w i • f i‖ ≤ w K*D := by
  simp only [sum_range_add,add_sub_cancel_left] at h ⊢
  simpa using weighted_prefix (fun i => f (K+i)) (fun i => w (K+i)) D (fun _ => hw _)
    (fun _ _ hi => hm (Nat.add_le_add_left hi K)) h j

theorem finite_error {b : ℕ} (hb : 1 < b) (n K j : ℕ) :
    |row b (K+j) n-row b K n| ≤ 4*b/((K:ℝ)+1) := by
  let v (i : ℕ) : ℝ := wave n b i
  have bv (i : ℕ) : ‖v i‖ ≤ 1 := by
    unfold v wave ThetaCotangentTriangle.reciprocalSign
    split_ifs <;> norm_num
  have h (i : ℕ) : ‖∑ t ∈ range i, v (t+1)‖ ≤ 2*b := by
    have H := period_prefix (by omega : 0 < b) v bv (fun i => by simp [v,wave_period])
      (reflect_period v (by simp [v,wave]) (fun t ht => by simp [v,wave_reflect hb n ht])) i
    simpa using H
  let w (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹
  have hm : Antitone w := by
    intro i l hi
    apply inv_anti₀ (by positivity : 0 < (i:ℝ)+1)
    exact_mod_cast Nat.add_le_add_right hi 1
  have H := weighted_suffix (fun i => v (i+1)) w (fun _ => by dsimp [w];positivity) hm K
    (D:=4*b) (fun t => (norm_sub_le ..).trans (by linarith only [h (K+t),h K])) j
  simpa only [row,w,smul_eq_mul,Real.norm_eq_abs,v,div_eq_inv_mul] using H

lemma ae_bound {f : H} {D : ℝ} (hD : 0 ≤ D) (h : ∀ᵐ x ∂haar, ‖f x‖ ≤ D) : ‖f‖ ≤ D := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hD h

theorem norm_error {b : ℕ} (hb : 1 < b) {K J : ℕ} (hl : K ≤ J) :
    ‖term b J-term b K‖ ≤ 4*b/((K:ℝ)+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  apply ae_bound (by positivity)
  filter_upwards [Lp.coeFn_sub (term b (K+j)) (term b K),lift_ae b (row b (K+j)),lift_ae b (row b K)]
    with x he hj hk
  rw [he]
  change |term b (K+j) x-term b K x| ≤ _
  rw [show term b (K+j) x=cylinder b (row b (K+j)) x from hj,
    show term b K x=cylinder b (row b K) x from hk]
  exact finite_error hb _ K j

lemma converges {b : ℕ} (hb : 1 < b) : ∃ Y : H, Tendsto (term b) atTop (𝓝 Y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (4*(b:ℝ)/ε)
  refine ⟨K,fun J hJ => ?_⟩
  rw [dist_eq_norm]
  apply (norm_error hb hJ).trans_lt
  apply (div_lt_iff₀ (by positivity)).mpr
  have L := (div_lt_iff₀ he).mp hK
  linarith only [L,he]

def full (b : ℕ) : H := if h : 1 < b then (converges h).choose else 0

theorem tendsto_full {b : ℕ} (hb : 1 < b) : Tendsto (term b) atTop (𝓝 (full b)) := by
  rw [full,dif_pos hb]
  exact (converges hb).choose_spec

theorem full_error {b : ℕ} (hb : 1 < b) (K : ℕ) :
    ‖full b-term b K‖ ≤ 4*b/((K:ℝ)+1) :=
  le_of_tendsto (((tendsto_full hb).sub_const _).norm) ((eventually_ge_atTop K).mono fun _ hJ => norm_error hb hJ)

#print axioms finite_error
#print axioms full_error
end Arxiv.«2501.03234».ThetaHardyEndpointNumerators
