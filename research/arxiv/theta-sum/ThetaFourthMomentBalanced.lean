import ThetaFourthMomentPowerBudget

/-! A fixed rectangle with an explicit polynomial bound on the normalized off-diagonal error. -/
namespace Arxiv.«2501.03234».ThetaFourthMomentBalanced
open Filter Real ThetaRectanglePrimeBound ThetaRectangleScales ThetaReciprocalCutoff
noncomputable section

theorem balanced {η : ℝ} (hη : 0<η) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      |residual p (cutoff p (4/5)) (cutoff p (1/10))|≤602*(p:ℝ)^(-1/10+η) := by
  let s := η/5
  have hs : 0< s := by dsimp [s];positivity
  filter_upwards [losses hs,eventually_ge_atTop (3:ℕ)] with p hL hp
  intro hprime
  let : Fact p.Prime := ⟨hprime⟩
  have odd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  apply (ThetaFourthMomentPowerBudget.bound (a:=4/5) (b:=1/10) odd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL.1 hL.2).trans
  have p1 : 1≤(p:ℝ) := by exact_mod_cast hprime.one_le
  have cap {v : ℝ} (h : v≤ -1/10+η) : (p:ℝ)^v≤(p:ℝ)^(-1/10+η) :=
    rpow_le_rpow_of_exponent_le p1 h
  calc
    _ ≤ 8*(p:ℝ)^(-1/10+η)+576*(p:ℝ)^(-1/10+η)+16*(p:ℝ)^(-1/10+η)+2*(p:ℝ)^(-1/10+η) := by
      apply add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_ <;>
        apply mul_le_mul_of_nonneg_left (cap ?_) (by norm_num) <;> (try dsimp only [s]) <;> linarith
    _ = _ := by ring

#print axioms balanced
end
end Arxiv.«2501.03234».ThetaFourthMomentBalanced
