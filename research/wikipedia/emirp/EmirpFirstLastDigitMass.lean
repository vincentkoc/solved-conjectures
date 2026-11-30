import EmirpTiedOrientationDensity

/-! The smaller-reversal count in one leading-digit block, resolved by the last digit. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

private theorem window_digits {n b k : ℕ} (pos : 0<b) (digit : b<10)
    (win : n∈Ico (b*10^k) ((b+1)*10^k)) :
    n/10^k=b ∧ reverse10 n/10^k=n%10 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp win
  have pw : 0<10^k := by positivity
  have a := (Nat.le_div_iff_mul_le pw).mpr lo
  have c := (Nat.div_lt_iff_lt_mul pw).mpr hi
  refine ⟨by omega,reverse_leading ((Nat.le_mul_of_pos_left _ pos).trans lo) ?_⟩
  rw [pow_succ']
  exact hi.trans_le (Nat.mul_le_mul_right _ digit)

theorem terminal_limit (ap : ProgressionCounts) {b d : ℕ} (pos : 0<b)
    (dd : d<10) (unit : d.Coprime 10) :
    Tendsto (fun k : ℕ => (row (fun n => n%10=d) b k:ℝ)*weight k) atTop (𝓝 (1/4:ℝ)) := by
  have lim := (scaled_block (ap 10 d (by decide) dd unit) (a:=b) (b:=b+1) pos (Nat.le_succ b)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  simpa only [row,weight,mul_div_assoc,Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    one_mul,show Nat.totient 10=4 by decide,Nat.cast_ofNat] using lim

private theorem count_less {b d : ℕ} (pos : 0<b) (digit : b<10) (small : d<b) (k : ℕ) :
    row (side false d) b k = row (fun n => n%10=d) b k := by
  classical
  unfold row block
  apply congrArg Finset.card
  ext n
  simp only [mem_filter,side,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨w,p,e,_⟩
    exact ⟨w,p,e⟩
  · rintro ⟨w,p,e⟩
    obtain ⟨l,r⟩ := window_digits pos digit w
    refine ⟨w,p,e,?_⟩
    by_contra! bad
    have cmp : n/10^k ≤ reverse10 n/10^k := Nat.div_le_div_right bad
    omega

private theorem count_greater {b d : ℕ} (pos : 0<b) (digit : b<10) (big : b<d) (k : ℕ) :
    row (side false d) b k = 0 := by
  classical
  unfold row block
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨w,_,e,cmp⟩ := mem_filter.mp hn
  obtain ⟨l,r⟩ := window_digits pos digit w
  have rev : reverse10 n<n := cmp
  have le : reverse10 n/10^k ≤ n/10^k := Nat.div_le_div_right rev.le
  omega

noncomputable def pairRate (b d : ℕ) : ℝ := if d<b then 1/4 else if d=b then 1/8 else 0

theorem pair_limit (ap : ProgressionCounts) {b d : ℕ} (pos : 0<b) (bd : b<10)
    (dd : d<10) (unit : d.Coprime 10) :
    Tendsto (fun k : ℕ => (row (side false d) b k:ℝ)*weight k) atTop (𝓝 (pairRate b d)) := by
  rcases lt_trichotomy d b with lo|eq|hi
  · simpa only [pairRate,if_pos lo,count_less pos bd lo] using terminal_limit ap (b:=b) pos dd unit
  · subst d
    simpa [pairRate] using tie_limit ap false pos bd unit
  · simp only [pairRate,if_neg hi.not_gt,if_neg hi.ne',count_greater pos bd hi,Nat.cast_zero,zero_mul]
    exact tendsto_const_nhds

#print axioms Emirp.Orientation.terminal_limit
#print axioms Emirp.Orientation.pair_limit

end Emirp.Orientation
