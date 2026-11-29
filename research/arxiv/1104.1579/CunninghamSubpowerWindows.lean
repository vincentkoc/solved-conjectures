import CunninghamClippedSieve
import CunninghamFixedProgressionCutoff

/-! An arbitrary divergent subpower roughness cutoff fits into complete
sieve bands without losing its exact local factors. -/
namespace CunninghamChain.PrimeModulusSieve
open Filter Real BrunBlocks
open scoped Topology
noncomputable section

def Subpower (z : ℕ → ℕ) : Prop :=
  Tendsto z atTop atTop ∧ ∀ A : ℕ, ∀ᶠ x : ℕ in atTop, (z x)^A ≤ x

theorem subpower_levels {z : ℕ → ℕ} (sub : Subpower z) (H W A : ℕ) (hH : 1<H) :
    ∀ᶠ x : ℕ in atTop, ∃ J : ℕ,
      z x ≤ level H J ∧ W ≤ level H J ∧ (level H J)^A ≤ x ∧
      (J:ℝ)+1 ≤ 2*log x+1 := by
  have squares : Tendsto (fun x : ℕ => (z x)^2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ sub.1
    filter_upwards with x
    exact Nat.le_self_pow (by decide) _
  filter_upwards [squares.eventually (cutoff_levels (W:=W) (A:=2) hH (by decide)),
    sub.2 (2*A),sub.2 1,sub.1.eventually_ge_atTop 1] with x levels size below pos
  obtain ⟨j,w,lo,hi,depth⟩ := levels
  have near : level H j ≤ z x := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp lo
  have sq : level H (j+1)=(level H j)^2 := by simp [level,Nat.pow_succ,←pow_mul]
  have far : z x < level H (j+1) := by
    rw [sq]
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    simpa only [←pow_mul] using hi
  refine ⟨j+1,far.le,w.trans (level_mono hH.le (Nat.le_succ j)),?_,?_⟩
  · rw [sq,←pow_mul]
    exact (Nat.pow_le_pow_left near _).trans size
  · rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at depth
    simp only [pow_one] at below
    have logle := log_le_log (by exact_mod_cast pos : (0:ℝ)<z x) (by exact_mod_cast below : (z x:ℝ)≤x)
    push_cast
    linarith only [depth,logle]

#print axioms subpower_levels
end
end CunninghamChain.PrimeModulusSieve
