import Green66QuantifiedShellReturns

/-! An upper height bound for the simultaneous witnesses and the number of rows it guarantees. -/

namespace Green66ShellHeightBudget
open Real Filter Green66QuantifiedShellReturns
open scoped Topology

theorem multiplier_cap {D H : ℕ} (d : 1 ≤ D) (h : 1 ≤ H) :
    multiplier D H ≤ (4*D*H)^6 := by
  let Z := 4*D*H
  have z1 : 1 ≤ Z := by change 0<4*D*H; positivity
  have four : 4 ≤ Z := by dsimp [Z]; nlinarith only [Nat.mul_le_mul d h]
  have hz : H ≤ Z := by dsimp [Z]; nlinarith only [Nat.mul_le_mul_right H d]
  have hp : H^4 ≤ Z^4 := Nat.pow_le_pow_left hz 4
  have pow : 2 ≤ Z^4 := by have := Nat.pow_le_pow_left four 4; omega
  have hd : H^4+2 ≤ 2*Z^4 := by omega
  have lead : 2*(D*H) ≤ Z := by dsimp [Z]; nlinarith only [Nat.zero_le (D*H)]
  have dd : 2*D ≤ Z := by dsimp [Z]; nlinarith only [Nat.mul_le_mul_left D h]
  dsimp [multiplier]
  calc
    _ ≤ Z*(D*(2*Z^4)) := Nat.mul_le_mul lead (Nat.mul_le_mul_left _ hd)
    _ = (2*D)*Z^5 := by ring
    _ ≤ Z*Z^5 := Nat.mul_le_mul_right _ dd
    _ = Z^6 := by ring

theorem log_height {X D H : ℕ} (x : 0<X) (d : 1 ≤ D) (h : 1 ≤ H)
    (bound : X ≤ (multiplier D H*(4*D*H)^(H^2))^4) :
    log X ≤ 4*((H:ℝ)^2+6)*(log (4*(D:ℝ))+log H) := by
  let z := 4*D*H
  have m := multiplier_cap d h
  have Xcap : X ≤ z^(4*(H^2+6)) := by
    calc
      _ ≤ _ := bound
      _ ≤ (z^6*z^(H^2))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ m) 4
      _ = _ := by rw [← pow_add,← pow_mul]; congr 1; ring
  have l := log_le_log (by exact_mod_cast x : 0<(X:ℝ))
    (show (X:ℝ) ≤ ((z:ℝ)^(4*(H^2+6):ℕ)) by exact_mod_cast Xcap)
  rw [log_pow] at l
  dsimp [z] at l
  push_cast at l
  rw [log_mul (by positivity) (by positivity)] at l
  linarith only [l]

theorem eventual_bound (D : ℕ) (hd : 1 ≤ D) :
    ∀ᶠ H : ℕ in atTop, ∀ X : ℕ, H^2 ≤ X → X ≤ (multiplier D H*(4*D*H)^(H^2))^4 →
      log X / 2 ≤ (H:ℝ)^2*log (log X) := by
  have hn : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp hn
  let C := log (4*(D:ℝ))
  filter_upwards [eventually_ge_atTop 24,hn.eventually_ge_atTop C,lg.eventually_ge_atTop 2,
    (tendsto_log_atTop.comp lg).eventually_ge_atTop (2*C+1)] with H h24 ch logH loglog
  intro X low high
  have h1 : 1 ≤ H := by omega
  have hR : (24:ℝ) ≤ H := by exact_mod_cast h24
  have h0 : 0 < (H:ℝ) := by linarith
  have s0 := sq_pos_of_pos h0
  have xl : (H:ℝ)^2 ≤ X := by exact_mod_cast low
  have x0 : 0 < X := lt_of_lt_of_le (pow_pos (by omega : 0<H) 2) low
  have up := log_height x0 hd h1 high
  change C ≤ (H:ℝ) at ch
  change 2 ≤ log (H:ℝ) at logH
  change 2*C+1 ≤ log (log (H:ℝ)) at loglog
  change log X ≤ 4*((H:ℝ)^2+6)*(C+log H) at up
  have logs := log_le_log s0 xl
  rw [log_pow] at logs
  norm_num1 at logs
  by_cases middle : log X ≤ 4*(H:ℝ)^2*log H
  · by_cases lowLog : log X ≤ (H:ℝ)^2
    · have unit : 1 ≤ log (log X) := by
        apply le_of_lt
        apply (lt_log_iff_exp_lt (by linarith)).mpr
        linarith [Real.exp_one_lt_three]
      nlinarith only [lowLog,mul_le_mul_of_nonneg_left unit s0.le,s0.le]
    · have l := log_le_log s0 (le_of_not_ge lowLog)
      rw [log_pow] at l
      norm_num1 at l
      nlinarith only [middle,mul_le_mul_of_nonneg_left l s0.le]
  · have lo : (H:ℝ)^2*log H ≤ log X := by
      nlinarith only [lt_of_not_ge middle,mul_nonneg s0.le (by linarith : 0 ≤ log (H:ℝ))]
    have ll := log_le_log (mul_pos s0 (by linarith)) lo
    rw [log_mul s0.ne' (by linarith : log (H:ℝ)≠0),log_pow] at ll
    norm_num1 at ll
    have e : 12*(C+log H) ≤ (H:ℝ)^2 := by
      nlinarith only [log_le_sub_one_of_pos h0,ch,mul_le_mul_of_nonneg_right hR h0.le]
    have l : 2*log H+2*C+1 ≤ log (log X) := by linarith only [ll,loglog]
    nlinarith only [up,e,mul_le_mul_of_nonneg_left l s0.le]

#print axioms Green66ShellHeightBudget.multiplier_cap
#print axioms Green66ShellHeightBudget.log_height
#print axioms Green66ShellHeightBudget.eventual_bound
end Green66ShellHeightBudget
