import Erdos478AlternatingPrefixTrials
import Erdos478BinomialResidualRecurrence

/-! A binomially smoothed Good–Toulmin score. A zero observed count
contributes zero, so evaluating it requires only labels in the sample. -/
namespace Erdos478.BinomialReadout

noncomputable def truncMean (s : ℝ) (k h : ℕ) :=
  trials (1-(1-s)^2) k (fun j ↦ stopped (1-s) s j h)

noncomputable def score (s : ℝ) (k h : ℕ) := 1-truncMean s k h

theorem score_zero (s : ℝ) (k : ℕ) : score s k 0=0 := by
  simp [score,truncMean,stopped,trials_const]

theorem trials_abs {s : ℝ} (lo : 0≤s) (hi : s≤1) (k : ℕ) (f : ℕ → ℝ) :
    |trials s k f|≤trials s k (fun j ↦ |f j|) := by
  induction k generalizing f with
  | zero => exact le_rfl
  | succ k ih =>
    rw [trials,trials]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hi)) (mul_le_mul_of_nonneg_left (ih _) lo)

theorem trunc_bound {s : ℝ} (pos : 0<s) (half : s≤1/2) (k h : ℕ) : |truncMean s k h|≤3^k := by
  let a := 1-s
  let q := 1-a^2
  have an : 0≤a := by dsimp [a];linarith
  have aq : 0≤q := by dsimp [q,a];nlinarith [sq_nonneg s,mul_nonneg pos.le (by linarith : 0≤2-s)]
  have qu : q≤1 := by dsimp [q];linarith [sq_nonneg a]
  have ge : 1≤a/s := (one_le_div pos).mpr (by dsimp [a];linarith)
  have each (j : ℕ) : |stopped a s j h|≤(a/s)^j := by
    by_cases l : h≤j
    · simp only [stopped,l,if_true,abs_pow,abs_div,abs_neg,abs_of_nonneg an,abs_of_pos pos]
      exact pow_le_pow_right₀ ge l
    · simp only [stopped,l,if_false,abs_zero];positivity
  have e := (trials_abs aq qu k _).trans (trials_mono aq qu k _ _ each)
  change |trials q k (fun j ↦ stopped a s j h)|≤3^k
  apply e.trans
  rw [trials_geom]
  have id : 1-q+q*(a/s)=a*(3-2*s) := by dsimp [q,a];field_simp;ring
  rw [id]
  apply pow_le_pow_left₀ (mul_nonneg an (by linarith))
  dsimp [a]
  nlinarith [mul_nonneg pos.le (by linarith : 0≤5-2*s)]

theorem score_step {s : ℝ} (pos : 0<s) (half : s≤1/2) (k h : ℕ) :
    |score s k (h+1)-score s k h|≤2*3^k := by
  rw [score,score,show 1-truncMean s k (h+1)-(1-truncMean s k h)=truncMean s k h-truncMean s k (h+1) by ring]
  linarith [abs_sub (truncMean s k h) (truncMean s k (h+1)),trunc_bound pos half k h,trunc_bound pos half k (h+1)]

theorem expected_positive {s : ℝ} (nz : s≠0) (k n : ℕ) :
    trials s (n+1) (score s k)=1-(1-s)*residual (1-s) k n := by
  let a := 1-s
  let q := 1-a^2
  have eg : trials s (n+1) (truncMean s k)=a*residual a k n := by
    change trials s (n+1) (fun h ↦ trials q k (fun j ↦ stopped a s j h))=_
    rw [trials_exchange]
    have id : (fun j ↦ trials s (n+1) (fun h ↦ stopped a s j h))=(fun j ↦ a^(n+1)*signedChoose n j) :=
      funext fun j ↦ stopped_transform nz n j
    rw [id,trials_mul]
    dsimp [residual,q]
    ring
  change trials s (n+1) (fun h ↦ 1-truncMean s k h)=_
  rw [trials_sub,trials_const,eg]

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.truncMean
#print axioms Erdos478.BinomialReadout.score
#print axioms Erdos478.BinomialReadout.score_zero
#print axioms Erdos478.BinomialReadout.trials_abs
#print axioms Erdos478.BinomialReadout.trunc_bound
#print axioms Erdos478.BinomialReadout.score_step
#print axioms Erdos478.BinomialReadout.expected_positive
