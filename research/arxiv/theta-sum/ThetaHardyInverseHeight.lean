import ThetaHardyRotationInverse
import ThetaHardyInverseBudget

/-! Every Hardy row above any fixed square-root height forces a quotient of square-root size. -/
noncomputable section
open Real Filter
namespace Arxiv.«2501.03234».ThetaHardyInverseHeight
open ThetaHardyRotationRows ThetaHardyRotationPeeling ThetaHardyInverseBudget

theorem original {t : ℝ} (ht : 0<t) : ∀ᶠ p : ℕ in atTop,∀ h : ℕ,t*√(p:ℝ)< |(S' h p:ℝ)| →
    ∃ m : ℕ,0< m ∧ m≤p ∧ ∃ q : ℚ,approximates (slope h p) m q ∧
      t*√(p:ℝ)/24<(m/q.den:ℕ) := by
  filter_upwards [negligible (show 0<t/2 by positivity),eventually_gt_atTop 0] with p ov pp h large
  let A := ⌊t*√(p:ℝ)/24⌋₊
  have pos : 0≤t*√(p:ℝ)/24 := by positivity
  have le : (A:ℝ)≤t*√(p:ℝ)/24 := Nat.floor_le pos
  have mag : ((1+6*(threshold p*Nat.log 2 (2*p)+2*A):ℕ):ℝ)< |(S' h p:ℝ)| := by
    unfold overhead at ov
    push_cast at ov ⊢
    nlinarith only [ov,le,large]
  have integer : (1+6*(threshold p*Nat.log 2 (2*p)+2*A):ℕ)< |S' h p| := by exact_mod_cast mag
  obtain ⟨m,mp,le,q,d,cut⟩ := ThetaHardyRotationInverse.extract pp (cube p) integer
  exact ⟨m,mp,le,q,d,(Nat.floor_lt pos).mp cut⟩

def error (h p : ℕ) (q : ℚ) : ℤ := ((h:ℤ)+p)*q.den-2*p*q.num

theorem product {h p m : ℕ} (hp : 0<p) {q : ℚ} (a : approximates (slope h p) m q) {t : ℝ} (ht : 0<t)
    (large : t*√(p:ℝ)/24<(m/q.den:ℕ)) :
    ((error h p q).natAbs:ℝ)*q.den < (48/t)*√(p:ℝ) := by
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have d : 0<(q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have m1 : 0<(m:ℝ)+1 := by positivity
  have simpErr : ((error h p q):ℝ)=(slope h p-(q:ℝ))*(2*p*q.den) := by
    unfold error ThetaHardyRotationRows.slope
    rw [Rat.cast_def]
    push_cast
    field_simp
    <;> ring
  have val : ((error h p q).natAbs:ℝ)≤(2*p)/((m:ℝ)+1) := by
    rw [Nat.cast_natAbs,Int.cast_abs,simpErr,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)*p*q.den)]
    exact (mul_le_mul_of_nonneg_right a.2 (by positivity)).trans_eq (by field_simp)
  have b : ((m/q.den:ℕ):ℝ)*q.den≤ m := by exact_mod_cast Nat.div_mul_le_self m q.den
  have cut := (mul_lt_mul_of_pos_right large d).trans_le b
  have root := sqrt_pos.mpr pr
  have step : t*√(p:ℝ)*q.den < 24*((m:ℝ)+1) := by linarith only [cut]
  have e := mul_lt_mul_of_pos_right step root
  have E : t*(p:ℝ)*q.den<24*√(p:ℝ)*((m:ℝ)+1) := by
    calc
      _ = (t*√(p:ℝ)*q.den)*√(p:ℝ) := by linear_combination -(t*q.den)*Real.mul_self_sqrt pr.le
      _ < _ := e.trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_right val d.le).trans_lt
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ m1 ht]
  linarith only [E]

end Arxiv.«2501.03234».ThetaHardyInverseHeight
#print axioms Arxiv.«2501.03234».ThetaHardyInverseHeight.original
#print axioms Arxiv.«2501.03234».ThetaHardyInverseHeight.product
