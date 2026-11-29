import ThetaLogTailWindow

/-! Removing a logarithm from a reciprocal-tail asymptotic by a fixed multiplicative window. -/
namespace Arxiv.«2501.03234».ThetaLogTailRemoval
open Finset Filter Topology Real ThetaLogTailWindow
noncomputable section

theorem original {u : ℕ → ℝ} {L : ℝ} (hu : ∀ n,0 ≤ u n) (hs : Summable u)
    (hv : Summable (fun n : ℕ => log n*u n)) (hL : 0 ≤ L)
    (H : Tendsto (fun Y : ℕ => (Y:ℝ)*total (fun n : ℕ => log n*u n) Y) atTop (𝓝 L)) :
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total u Y) atTop (𝓝 L) := by
  let v := fun n : ℕ => log n*u n
  let Z := fun Y : ℕ => (Y:ℝ)*total v Y
  let T := fun Y : ℕ => ((Y:ℝ)*log Y)*total u Y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < min (ε/4) 1 := lt_min (by positivity) one_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp H _ hδ)
  obtain ⟨A,hA⟩ := exists_nat_gt (4*(L+1)/ε)
  have hAp : 0<(A:ℝ) := (by positivity : 0<4*(L+1)/ε).trans hA
  have Ap : 0<A := Nat.cast_pos.mp hAp
  have hver : (L+1)/(A:ℝ) < ε/4 := by
    apply (div_lt_iff₀ hAp).mpr
    have := (div_lt_iff₀ hε).mp hA
    linarith
  have hr : Tendsto (fun Y : ℕ => log A*(L+1)/log Y) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop _
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (1:ℕ),hr.eventually_lt_const (show 0<ε/4 by positivity)] with Y hY h1 herr
  have hYp := Nat.cast_pos (α:=ℝ).mpr (Nat.zero_lt_of_lt h1)
  have hlog := log_pos (Nat.one_lt_cast (α:=ℝ).mpr h1)
  have hlogA : 0 ≤ log A := log_nonneg (by exact_mod_cast Ap)
  have hyAY : Y≤A*Y := Nat.le_mul_of_pos_left _ Ap
  have near₁ := hN Y hY
  have near₂ := hN (A*Y) (hY.trans hyAY)
  change dist (Z Y) L < _ at near₁
  change dist (Z (A*Y)) L < _ at near₂
  rw [Real.dist_eq,abs_lt] at near₁ near₂
  obtain ⟨lo,up⟩ := windows hu hs hv Ap (Nat.zero_lt_of_lt h1)
  have tU : T Y ≤ Z Y := by
    simpa only [T,Z,v,mul_assoc] using mul_le_mul_of_nonneg_left lo hYp.le
  have cap : T Y ≤ L+1 := by linarith only [tU,near₁.2,min_le_right (ε/4) 1]
  have far : (Y:ℝ)*total v (A*Y) < ε/4 := by
    apply lt_of_le_of_lt _ hver
    apply (le_div_iff₀ hAp).mpr
    have hh := near₂.2
    change ((A*Y:ℕ):ℝ)*total v (A*Y)-L < _ at hh
    push_cast at hh
    linarith only [hh,min_le_right (ε/4) 1]
  have small : (Y:ℝ)*log A*total u Y < ε/4 := by
    have h := mul_le_mul_of_nonneg_left cap (div_nonneg hlogA hlog.le)
    have e : log A/log Y*T Y=(Y:ℝ)*log A*total u Y := by dsimp [T];field_simp
    have e' : log A/log Y*(L+1)=log A*(L+1)/log Y := by ring
    rw [e,e'] at h;exact h.trans_lt herr
  rw [Nat.cast_mul,log_mul hAp.ne' hYp.ne'] at up
  have u' := mul_le_mul_of_nonneg_left up hYp.le
  rw [Real.dist_eq,abs_lt]
  change -ε < T Y-L ∧ T Y-L < ε
  constructor
  · change _ ≤ _ at u'
    dsimp only [Z,T,v] at *
    linarith only [u',near₁.1,min_le_left (ε/4) 1,far,small,hε]
  · linarith only [tU,near₁.2,min_le_left (ε/4) 1,hε]

#print axioms original
end
end Arxiv.«2501.03234».ThetaLogTailRemoval
