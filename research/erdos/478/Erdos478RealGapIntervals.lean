import Erdos478RealFallingMidpoints

/-! A root of the perturbed falling factorial lies strictly between
each pair of consecutive half-integers around its original integer roots. -/
namespace Erdos478.MultiplicativeErasures
open Polynomial Set
noncomputable section

theorem alternating_midpoint_signs {k i : ℕ} (large : 6≤k) (hi : i<k) :
    let f := descPochhammer ℝ k-1
    (f.eval (halfGrid i)<0 ∧ 0<f.eval (halfGrid (i+1))) ∨
    (0<f.eval (halfGrid i) ∧ f.eval (halfGrid (i+1))<0) := by
  let l := (descPochhammer ℝ k).eval (halfGrid i)
  let r := (descPochhammer ℝ k).eval (halfGrid (i+1))
  have step : halfGrid i+1=halfGrid (i+1) := by simp [halfGrid];ring
  have prod : r*(halfGrid (i+1)-k)=halfGrid (i+1)*l := by
    simpa only [step,l,r] using falling_shift_identity k (halfGrid i)
  have pos : 0<halfGrid (i+1) := by
    have non : (0:ℝ) ≤ i := by positivity
    simp only [halfGrid,Nat.cast_add,Nat.cast_one]
    linarith only [non]
  have neg : halfGrid (i+1)-(k:ℝ)<0 := by
    have n : (i:ℝ)+1≤k := by exact_mod_cast hi
    simp only [halfGrid,Nat.cast_add,Nat.cast_one]
    linarith only [n]
  have left : 1 < |l| := half_grid_abs_gt_one large i
  have right : 1 < |r| := half_grid_abs_gt_one large (i+1)
  dsimp only
  simp only [eval_sub,eval_one]
  change (l-1<0 ∧ 0<r-1) ∨ (0<l-1 ∧ r-1<0)
  by_cases lp : 0<l
  · have hp : 0<r*(halfGrid (i+1)-k) := prod.symm ▸ mul_pos pos lp
    have rn : r<0 := ((mul_pos_iff.mp hp).resolve_left (fun z => (not_lt_of_ge neg.le) z.2)).1
    rw [abs_of_pos lp] at left
    exact Or.inr ⟨by linarith only [left],by linarith only [rn]⟩
  · rw [abs_of_nonpos (le_of_not_gt lp)] at left
    have ln : l<0 := by linarith only [left]
    have hn : r*(halfGrid (i+1)-k)<0 := prod.symm ▸ mul_neg_of_pos_of_neg pos ln
    have rp : 0<r := ((mul_neg_iff.mp hn).resolve_right (fun z => (not_lt_of_ge neg.le) z.2)).1
    rw [abs_of_pos rp] at right
    exact Or.inl ⟨by linarith only [ln],by linarith only [right]⟩

theorem root_in_half_grid_interval {k i : ℕ} (large : 6≤k) (hi : i<k) :
    ∃ x∈Ioo (halfGrid i) (halfGrid (i+1)),(descPochhammer ℝ k-1).IsRoot x := by
  let f := descPochhammer ℝ k-1
  have increasing : halfGrid i≤halfGrid (i+1) := by simp [halfGrid]
  have cont := f.continuous.continuousOn (s:=Icc (halfGrid i) (halfGrid (i+1)))
  rcases alternating_midpoint_signs large hi with up|down
  · exact intermediate_value_Ioo increasing cont up
  · exact intermediate_value_Ioo' increasing cont ⟨down.2,down.1⟩

#print axioms alternating_midpoint_signs
#print axioms root_in_half_grid_interval
end
end Erdos478.MultiplicativeErasures
