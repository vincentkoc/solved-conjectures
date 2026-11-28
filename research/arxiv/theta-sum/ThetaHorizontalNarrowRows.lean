import ThetaHorizontalPrimeArcs
import ThetaHorizontalTrimmedWave
import ThetaHorizontalShellSignal

/-! Sublinear counts for the grid of rational directions in the prime's horizontal signal. -/
namespace Arxiv.«2501.03234».ThetaHorizontalNarrowRows
open Finset Filter Real ThetaHorizontalRationalArcs ThetaHorizontalPrimeArcs ThetaHorizontalShellSignal
noncomputable section

def height (a : ℝ) (R : ℕ) := ⌊(R:ℝ)^a⌋₊

theorem height_le {R : ℕ} (hR : 1≤R) {a : ℝ} (ha : a≤1) : height a R≤R := by
  have hr : (1:ℝ)≤R := by exact_mod_cast hR
  have h := (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg R) a)).trans (rpow_le_rpow_of_exponent_le hr ha)
  rw [rpow_one] at h
  exact_mod_cast h

theorem rows (B : ℝ) {a b β : ℝ} (ha : 0≤a) (hb : 0≤b) (hlo : 1/2+a+b<β) (hhi : β<1) :
    ∀ᶠ k : ℕ in atTop,∀ p j : ℕ,p.Prime → _root_.Odd p → 2^k<p → 0<j → j<p →
    log (p:ℝ)≤B*((k:ℝ)+1)^2 → ((flagged p j (2^k) (height a (2^k)) (height b (2^k))).card:ℝ)
      ≤3*((2:ℝ)^k)^β := by
  let σ := (1/2+(β-a-b))/2
  let δ := β-a-b-σ
  have hσ : 1/2<σ := by dsimp [σ];linarith
  have ht : σ≤1 := by dsimp [σ];linarith
  have hδ : 0<δ := by dsimp [δ,σ];linarith
  filter_upwards [shell (B:=B) hσ ht hδ] with k h
  intro p j hp ho hr hj hj' hlog
  let X := (2:ℝ)^k
  have hX : 1≤X := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hX' : 0<X := lt_of_lt_of_le zero_lt_one hX
  have h₁ := height_le (R:=2^k) (Nat.one_le_pow _ _ (by decide)) (show a≤1 by linarith)
  have h₂ := height_le (R:=2^k) (Nat.one_le_pow _ _ (by decide)) (show b≤1 by linarith)
  have hh := h p j _ _ hp ho hr hj hj' (h₁.trans_lt hr) (h₂.trans hr.le) hlog
  have hv (t : ℝ) : (height t (2^k):ℝ)≤X^t := by
    simpa only [height,Nat.cast_pow,Nat.cast_ofNat,X] using Nat.floor_le (rpow_nonneg (Nat.cast_nonneg (2^k)) t)
  have hB : 1≤X^b := one_le_rpow hX hb
  apply hh.trans
  calc
    _ ≤ X^a*(3*X^b)*X^(σ+δ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (hv a) (by linarith only [hv b,hB]) (by positivity) (by positivity)
    _ = 3*X^β := by
      rw [show X^a*(3*X^b)=3*(X^a*X^b) by ring,←rpow_add hX',mul_assoc,←rpow_add hX']
      dsimp [δ];ring_nf

theorem log_window {p N k : ℕ} (hp : p.Prime) (hw : ThetaReciprocalResonance.window p N (1/8))
    (hR : N≤2^k) : log (p:ℝ)≤512^2*((k:ℝ)+1)^2 := by
  have hpos : 0<(N:ℝ) := (exp_pos _).trans_le hw.1
  have hx := (le_log_iff_exp_le hpos).mpr hw.1
  have hh : log (N:ℝ)≤(k:ℝ)*log 2 := by
    rw [←log_pow]
    apply log_le_log hpos
    exact_mod_cast hR
  have hl : log 2≤1 := by linarith only [log_two_lt_d9]
  have hU : sqrt (log (p:ℝ))≤512*((k:ℝ)+1) := by
    have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) k)
    linarith only [hx,hh,ht]
  have h := pow_le_pow_left₀ (sqrt_nonneg _) hU 2
  rw [sq_sqrt (log_nonneg (by exact_mod_cast hp.one_le)),mul_pow] at h
  exact h

#print axioms rows
#print axioms log_window
end
end Arxiv.«2501.03234».ThetaHorizontalNarrowRows
