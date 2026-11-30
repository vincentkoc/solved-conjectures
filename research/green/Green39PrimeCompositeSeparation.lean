import Green39PrimeWindowEnvelope

/-! # At the optimal composite-order window, every prime-order fixed template fails -/

open Finset Filter Topology Real Green39PrimeWindowEnvelope Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39PrimeCompositeSeparation

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

theorem vanishing {b : ℕ → ℝ} (below : Tendsto (fun k : ℕ => b k/(k:ℝ)-log k) atTop atBot)
    {ε : ℝ} (eps : 0<ε) : ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k →
      ∀ T : Finset (ZMod p), (T.card:ℝ) ≤ b k → chance (fun A => A+T=univ) k < ε := by
  let c := -log (4/ε)
  have ex : exp (-c) = 4/ε := by dsimp [c]; rw [neg_neg, exp_log (by positivity)]
  have tiny : envelope c < ε/2 := by
    unfold envelope
    rw [ex]
    apply (div_lt_iff₀ (show 0<2+4/ε by positivity)).mpr
    field_simp;linarith only [eps]
  filter_upwards [uniform c (ε/2) (by positivity), below.eventually_le_atBot c,
    eventually_ge_atTop (1:ℕ)] with k h hk pos
  intro p inst hp sq T size
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have rate : b k ≤ (k:ℝ)*(log k+c) := by
    have a : b k / k ≤ log k+c := by linarith only [hk]
    simpa [mul_comm] using (div_le_iff₀ kp).mp a
  exact (h p hp sq T (size.trans rate)).trans (by linarith only [tiny])

theorem composite_window (c : ℝ) {ε : ℝ} (eps : 0<ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.Prime → p.sqrt=k → ∀ T : Finset (ZMod p),
    (T.card:ℝ) ≤ k*(log k-log (log k)+c) → chance (fun A => A+T=univ) k < ε := by
  apply vanishing (b := fun k : ℕ => (k:ℝ)*(log k-log (log k)+c)) _ eps
  have top := tendsto_log_atTop.comp Green39CouponWindowScale.log_top
  have h := (tendsto_neg_atTop_atBot.comp top).atBot_add (tendsto_const_nhds (x:=c))
  apply (show Tendsto (fun k : ℕ => -log (log k)+c) atTop atBot from h).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k pos
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  field_simp;ring

#print axioms vanishing
#print axioms composite_window

end Green39PrimeCompositeSeparation
