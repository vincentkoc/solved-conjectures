import MahlerCylinderLengths

/-! # Two-sided counts in every translated dyadic block -/

open Finset
namespace Mahler32.Survivors

noncomputable def live (l : ℝ) : ℝ := if 0<l then 1 else 0

theorem split_stat (f : ℝ → ℝ) (k m : ℕ) :
    f (cap (k+1) m) + f (cap (k+1) (m+2^k)) =
      f (child 0 (cap k m)) + f (child 1 (cap k m)) := by
  have eq := cap_shift k m 1
  simp only [Nat.mul_one] at eq
  simp only [cap,orbit_parity_flip,eq]
  rcases (show orbit k m%2=0 ∨ orbit k m%2=1 by omega) with h|h
  · simp [h]
  · simp [h,add_comm]

theorem block_split (f : ℝ → ℝ) (k a : ℕ) :
    (∑ j ∈ range (2^(k+1)), f (cap (k+1) (a+j))) =
      ∑ j ∈ range (2^k), (f (child 0 (cap k (a+j)))+f (child 1 (cap k (a+j)))) := by
  rw [pow_succ,Nat.mul_two,sum_range_add,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  convert split_stat f k (a+j) using 2 <;> first | rfl | congr 2 <;> omega

theorem block_mass (k a : ℕ) : (∑ j ∈ range (2^k), cap k (a+j))=(3/2:ℝ)^k := by
  induction k with
  | zero => simp [cap]
  | succ k ih =>
    rw [pow_succ (2:ℕ),Nat.mul_two,sum_range_add,← sum_add_distrib]
    calc
      _ = ∑ j ∈ range (2^k), (3/2)*cap k (a+j) := by
        apply sum_congr rfl
        intro j _
        convert children k (a+j) using 2 <;> first | rfl | congr 1 <;> omega
      _ = _ := by rw [← mul_sum,ih,pow_succ]; ring

theorem live_split {l : ℝ} (hl : 0≤l) :
    live (child 0 l)+live (child 1 l) ≤ live l+(3/2)*l := by
  by_cases h : l=0
  · subst l; norm_num [child,live]
  have pos := lt_of_le_of_ne hl (Ne.symm h)
  have left : 0 < min 1 ((3/2)*l) := lt_min (by norm_num) (by linarith)
  by_cases t : 1 < (3/2)*l
  · have right : 0 < max 0 ((3/2)*l-1) := lt_max_of_lt_right (by linarith)
    simp only [child,if_true,one_ne_zero,if_false,live,if_pos pos,if_pos left,if_pos right]
    linarith
  · have right : max 0 ((3/2)*l-1)=0 := max_eq_left (by linarith)
    simp only [child,if_true,one_ne_zero,if_false,live,if_pos pos,if_pos left,right,lt_self_iff_false]
    linarith

noncomputable def liveCount (k a : ℕ) : ℝ := ∑ j ∈ range (2^k), live (cap k (a+j))

theorem count_lower (k a : ℕ) : (3/2:ℝ)^k ≤ liveCount k a := by
  rw [← block_mass k a]
  apply sum_le_sum
  intro j _
  obtain ⟨l,r⟩ := cap_bounds k (a+j)
  by_cases h : 0<cap k (a+j)
  · simpa [live,h] using r
  · simp [live,h,le_of_not_gt h]

theorem count_upper (k a : ℕ) : liveCount k a ≤ 3*(3/2:ℝ)^k-2 := by
  induction k with
  | zero => norm_num [liveCount,cap,live]
  | succ k ih =>
    unfold liveCount at ⊢
    rw [block_split]
    have b := sum_le_sum (s:=range (2^k)) (fun j _ => live_split (cap_bounds k (a+j)).1)
    refine b.trans ?_
    rw [sum_add_distrib,← mul_sum,block_mass,pow_succ]
    change liveCount k a + _ ≤ _
    linarith

end Mahler32.Survivors

#print axioms Mahler32.Survivors.split_stat
#print axioms Mahler32.Survivors.block_split
#print axioms Mahler32.Survivors.block_mass
#print axioms Mahler32.Survivors.live_split
#print axioms Mahler32.Survivors.count_lower
#print axioms Mahler32.Survivors.count_upper
