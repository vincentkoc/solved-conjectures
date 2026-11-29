import Green53WeightedMaskCounts

/-! # Positive rank transfers for an ordered sequence of retained types -/

open scoped Pointwise

namespace Green53MaskSpectrum

def rank_schedule (N : ℕ) (flags : List Bool) (g : ℕ→ℕ) : ℕ→ℕ :=
  match flags with
  | [] => g
  | b::bs => rank_step N b (rank_schedule (2*N) bs g)

theorem schedule_append (N : ℕ) (front back : List Bool) (g : ℕ→ℕ) :
    rank_schedule N (front++back) g =
    rank_schedule N front (rank_schedule (2^front.length*N) back g) := by
  induction front generalizing N with
  | nil => simp [rank_schedule]
  | cons b bs ih =>
    simp only [List.cons_append,List.length_cons,rank_schedule,pow_succ]
    rw [ih,mul_assoc]

theorem rank_step_pos (N m : ℕ) (keep : Bool) (g : ℕ→ℕ) (hm : 0 < m) (hg : 0 < g m) :
    0 < rank_step N keep g m := by
  unfold rank_step
  exact Nat.add_pos_left (Nat.mul_pos hm hg) _

theorem schedule_pos (N m : ℕ) (bs : List Bool) (g : ℕ→ℕ) (hm : 0 < m)
    (hg : ∀ i,0 < i → 0 < g i) : 0 < rank_schedule N bs g m := by
  induction bs generalizing N with
  | nil => exact hg _ hm
  | cons b bs ih => exact rank_step_pos N m b _ hm (ih (2*N))

theorem step_strict (N m : ℕ) (b : Bool) (g h : ℕ→ℕ) (hm : 0 < m) (bound : m≤N)
    (lt : ∀ i,0 < i → i≤2*N → g i < h i) : rank_step N b g m < rank_step N b h m := by
  have one := Nat.mul_lt_mul_of_pos_left (lt m hm (by omega)) hm
  have two := Nat.mul_le_mul_left (N-m) (lt (2*m) (by omega) (by omega)).le
  cases b <;> simp only [rank_step,Bool.false_eq_true,if_false,if_true,add_zero] <;> omega

theorem schedule_strict (N m : ℕ) (bs : List Bool) (g h : ℕ→ℕ) (hm : 0 < m) (bound : m≤N)
    (lt : ∀ i,0 < i → i≤2^bs.length*N → g i < h i) :
    rank_schedule N bs g m < rank_schedule N bs h m := by
  induction bs generalizing m N with
  | nil => exact lt _ hm (by simpa using bound)
  | cons b bs ih =>
    apply step_strict _ _ _ _ _ hm bound
    intro i pos cap
    apply ih _ _ pos cap
    simpa only [List.length_cons,pow_succ,mul_assoc] using lt

theorem schedule_mono (N m : ℕ) (bs : List Bool) (g h : ℕ→ℕ) (cap : m≤N)
    (le : ∀ i,i≤2^bs.length*N → g i≤h i) :
    rank_schedule N bs g m≤rank_schedule N bs h m := by
  induction bs generalizing m N with
  | nil => exact le _ (by simpa using cap)
  | cons b bs ih =>
    have old (i : ℕ) (hi : i≤2*N) := ih (2*N) i hi (by simpa only [List.length_cons,pow_succ,mul_assoc] using le)
    have a := Nat.mul_le_mul_left m (old m (by omega))
    have z := Nat.mul_le_mul_left (N-m) (old (2*m) (by omega))
    change rank_step N b _ m≤rank_step N b _ m
    cases b <;> simp only [rank_step,Bool.false_eq_true,if_false,if_true,add_zero] <;> omega

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.rank_schedule
#print axioms Green53MaskSpectrum.schedule_append
#print axioms Green53MaskSpectrum.rank_step_pos
#print axioms Green53MaskSpectrum.schedule_pos
#print axioms Green53MaskSpectrum.step_strict
#print axioms Green53MaskSpectrum.schedule_strict
#print axioms Green53MaskSpectrum.schedule_mono
