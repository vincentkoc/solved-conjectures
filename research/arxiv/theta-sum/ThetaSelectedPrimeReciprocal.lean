import ThetaPrimeLogReciprocalTail
import ThetaLogTailRemoval

/-! The reciprocal tail of any selected primes for which a von Mangoldt mean is known. -/
namespace Arxiv.«2501.03234».ThetaSelectedPrimeReciprocal
open Finset Filter Topology Real ThetaReciprocalTailAbel ThetaPrimeLogReciprocalTail ThetaLogTailWindow
noncomputable section

def selected (P : ℕ → Prop) (f : ℕ → ℝ) (n : ℕ) : ℝ := by classical exact if n.Prime ∧ P n then f n else 0

theorem summable_w : Summable w := by
  apply Summable.of_nonneg_of_le ThetaReciprocalTailAbel.nonneg _ (Real.summable_nat_pow_inv.mpr (by decide : 1<2))
  intro n
  rcases n with _|n
  · simp [w]
  · have h := Nat.cast_pos (α:=ℝ).mpr (Nat.succ_pos n)
    unfold w;rw [one_div]
    apply inv_anti₀ (pow_pos h 2)
    rw [sq];gcongr;linarith

theorem summable_selected {P : ℕ → Prop} {f : ℕ → ℝ} (h : Summable f) : Summable (selected P f) := by
  classical
  apply (h.indicator {n : ℕ | n.Prime ∧ P n}).congr
  intro n;by_cases hp : n.Prime ∧ P n <;> simp [selected,Set.indicator,hp]

theorem original (P : ℕ → Prop) {L : ℝ} (hL : 0 ≤ L)
    (H : Tendsto (fun n : ℕ => ThetaNaturalPrimeMeans.selectedPsi P n/n) atTop (𝓝 L)) :
    Tendsto (fun Y : ℕ => ((Y:ℝ)*log Y)*total (selected P w) Y) atTop (𝓝 L) := by
  classical
  obtain ⟨hs,hv⟩ := ThetaPrimeLogReciprocalTail.original P hL H
  have u0 (n : ℕ) : 0 ≤ selected P w n := by unfold selected;split <;> simp [ThetaReciprocalTailAbel.nonneg]
  have e : (fun n : ℕ => log n*selected P w n)=fun n => b P n*w n := by
    funext n;by_cases hp : n.Prime ∧ P n <;> simp [selected,b,hp]
  apply ThetaLogTailRemoval.original u0 (summable_selected summable_w) (e ▸ hs) hL
  rw [e];apply hv.congr';apply Eventually.of_forall;intro y
  change (y:ℝ)*ThetaCesaroReciprocalTail.tail (b P) y=(y:ℝ)*total (fun n => b P n*w n) y
  rw [shifted hs];rfl

#print axioms original
end
end Arxiv.«2501.03234».ThetaSelectedPrimeReciprocal
