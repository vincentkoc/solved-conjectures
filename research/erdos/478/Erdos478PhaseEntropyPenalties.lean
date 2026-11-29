import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # An explicit logarithmic error and the uniform exponent it implies -/
namespace Erdos478.ConditionalFactorialInformation
open Real
noncomputable section

theorem log_penalty {u d e : ℝ} (large : 1+log 2≤u) (lo : u-log 2≤d)
    (core : 6*d≤11*e+log 1331+73+18*log (2+d)) :
    6*u≤11*e+log 1331+73+6*log 2+18*log (2+u) := by
  let a := u-log 2
  have ha : 1≤a := by dsimp [a];linarith
  have hd : a≤d := lo
  have pa : 0<2+a := by linarith
  have pd : 0<2+d := by linarith
  have l := log_le_sub_one_of_pos (div_pos pd pa)
  rw [log_div pd.ne' pa.ne'] at l
  have q : (2+d)/(2+a)-1=(d-a)/(2+a) := by field_simp;ring
  rw [q] at l
  have denom : (d-a)/(2+a)≤(d-a)/3 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have lg : log (2+a)≤log (2+u) := log_le_log pa (by dsimp [a];linarith only [log_nonneg (by norm_num : (1:ℝ)≤2)])
  have sub := l.trans denom
  dsimp [a] at sub lg
  linarith only [core,sub,lg]

theorem exponent_cutoff {β : ℝ} (hb : β<6/11) :
    ∃ B : ℝ, 2≤B ∧ ∀ u e : ℝ,B≤u →
      6*u≤11*e+log 1331+73+6*log 2+18*log (2+u) → β*u<e := by
  let gap := 6-11*β
  have pg : 0<gap := by dsimp [gap];linarith
  let A := 36/gap
  have pa : 0<A := div_pos (by norm_num) pg
  let C := log 1331+73+6*log 2+18*(log A+2/A-1)
  refine ⟨max 2 (2*C/gap+1),le_max_left ..,?_⟩
  intro u e hu cut
  have big := (le_max_left 2 (2*C/gap+1)).trans hu
  have beyond := (le_max_right 2 (2*C/gap+1)).trans hu
  have extra : 2*C< u*gap := (div_lt_iff₀ pg).mp (by linarith only [beyond])
  have pu : 0<2+u := by linarith
  have logBound := log_le_sub_one_of_pos (div_pos pu pa)
  rw [log_div pu.ne' pa.ne',add_div] at logBound
  have scale : 18*(u/A)=u*gap/2 := by dsimp [A];field_simp;ring
  change 2*(log 1331+73+6*log 2+18*(log A+2/A-1))<u*gap at extra
  dsimp [gap] at extra scale
  linarith only [extra,cut,scale,logBound]

#print axioms log_penalty
#print axioms exponent_cutoff
end
end Erdos478.ConditionalFactorialInformation
