import ThetaReciprocalTailAbel

/-! The weighted inverse-square tail of any nonnegative sequence with a Cesàro limit. -/
namespace Arxiv.«2501.03234».ThetaCesaroReciprocalTail
open Finset Filter Topology ThetaReciprocalTailAbel
noncomputable section

def tail (b : ℕ → ℝ) (Y : ℕ) : ℝ := ∑' i : ℕ,b (Y+i)*w (Y+i)

theorem control {b : ℕ → ℝ} {L ε : ℝ} (hε : 0<ε)
    (H : Tendsto (fun n : ℕ => (∑ j∈range n,b j)/(n:ℝ)) atTop (𝓝 L)) :
    ∀ᶠ n : ℕ in atTop,|meanError b L n| ≤ ε*n := by
  filter_upwards [(Metric.tendsto_nhds.mp H ε hε),eventually_gt_atTop (0:ℕ)] with n h hn
  have hp := Nat.cast_pos (α:=ℝ).mpr hn
  rw [Real.dist_eq] at h
  have eq : (∑ j∈range n,b j)/(n:ℝ)-L=meanError b L n/n := by unfold meanError;field_simp
  rw [eq,abs_div,abs_of_pos hp] at h
  exact (div_le_iff₀ hp).mp h.le

theorem finite_bound {b : ℕ → ℝ} {Y : ℕ} {ε L : ℝ} (hY : 0<Y) (hε : 0 ≤ ε)
    (H : ∀ n≥Y,|meanError b L n| ≤ ε*n) (M : ℕ) :
    |(∑ i∈range M,b (Y+i)*w (Y+i))-L*((Y:ℝ)⁻¹-((Y+M:ℕ):ℝ)⁻¹)| ≤ 4*ε/Y := by
  have h := finite hY hε H M
  simpa only [sub_mul,sum_sub_distrib,←mul_sum,series hY] using h

theorem original {b : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hb : ∀ n,0 ≤ b n)
    (H : Tendsto (fun n : ℕ => (∑ j∈range n,b j)/(n:ℝ)) atTop (𝓝 L)) :
    Summable (fun n => b n*w n) ∧ Tendsto (fun Y : ℕ => (Y:ℝ)*tail b Y) atTop (𝓝 L) := by
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp (control zero_lt_one H)
  let Y := Y₀+1
  have hY : 0<Y := Nat.succ_pos _
  have H₀ (n : ℕ) (hn : Y≤n) := hY₀ n ((Nat.le_succ Y₀).trans hn)
  have hs : Summable (fun i : ℕ => b (Y+i)*w (Y+i)) := by
    apply summable_of_sum_range_le (fun i => mul_nonneg (hb _) (nonneg _)) (c:=4/Y+L*(Y:ℝ)⁻¹)
    intro M
    have bound := (abs_le.mp (finite_bound hY zero_le_one H₀ M)).2
    have hz : 0 ≤ L*((Y+M:ℕ):ℝ)⁻¹ := by positivity
    linarith only [bound,hz]
  have whole : Summable (fun n => b n*w n) := (summable_nat_add_iff Y).mp (by simpa only [Nat.add_comm] using hs)
  refine ⟨whole,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (control (show 0<ε/8 by positivity) H)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with y hy hp
  have py := Nat.cast_pos (α:=ℝ).mpr hp
  have hsy : Summable (fun i : ℕ => b (y+i)*w (y+i)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff y).mpr whole
  have htop : Tendsto (fun M : ℕ => ((y+M:ℕ):ℝ)) atTop atTop :=
    by simpa only [Function.comp_def,Nat.add_comm y] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat y)
  have hlim := hsy.hasSum.tendsto_sum_nat.sub
    (tendsto_const_nhds (x:=L) |>.mul ((tendsto_const_nhds (x:=(y:ℝ)⁻¹)).sub htop.inv_tendsto_atTop))
  have B : |tail b y-L*(y:ℝ)⁻¹| ≤ 4*(ε/8)/y := by
    simp only [sub_zero] at hlim
    apply le_of_tendsto hlim.abs
    exact Eventually.of_forall (finite_bound hp (by positivity) (fun n hn => hN n (hy.trans hn)))
  have K := mul_le_mul_of_nonneg_left B py.le
  rw [←abs_of_pos py,←abs_mul] at K
  simp only [abs_of_pos py] at K
  rw [Real.dist_eq]
  have e : (y:ℝ)*(tail b y-L*(y:ℝ)⁻¹)=(y:ℝ)*tail b y-L := by field_simp
  rw [e] at K
  have e' : (y:ℝ)*(4*(ε/8)/y)=ε/2 := by field_simp;ring
  rw [e'] at K;linarith

#print axioms control
#print axioms original
end
end Arxiv.«2501.03234».ThetaCesaroReciprocalTail
