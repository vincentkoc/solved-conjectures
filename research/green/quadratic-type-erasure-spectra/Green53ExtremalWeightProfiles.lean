import Green53SortedErasureSchedules

/-! # Closed form for the largest intersection with a fixed number of erased types -/

open scoped Pointwise

open scoped BigOperators
namespace Green53MaskSpectrum

def free_product (N : ℕ) (k : ℕ) : ℕ :=
  match k with | 0 => 1 | j+1 => N*free_product (2*N) j

theorem free_product_power (a k : ℕ) :
    free_product (2^a) k=2^(∑ i∈Finset.range k,(a+i)) := by
  induction k generalizing a with
  | zero => simp [free_product]
  | succ k ih =>
    rw [free_product,show 2*2^a=2^(a+1) by rw [pow_succ,Nat.mul_comm],ih,Finset.sum_range_succ']
    simp only [add_zero,←pow_add]
    congr 1
    rw [Nat.add_comm]
    apply congrArg (·+a)
    apply Finset.sum_congr rfl
    intro i _; omega

theorem free_run (N m k : ℕ) (cap : m≤N) :
    rank_schedule N (List.replicate k false) (fun _ => 1) m=free_product N k := by
  induction k generalizing N m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,rank_schedule,rank_step]
    simp only [Bool.false_eq_true,if_false]
    rw [ih (2*N) m (by omega),ih (2*N) (2*m) (by omega),←Nat.add_mul]
    have h : m+(N-m)=N := by omega
    rw [h,free_product]

theorem initial_ones_run (N t : ℕ) (g : ℕ→ℕ) :
    rank_schedule N (List.replicate t true) g 1 = g 1 := by
  induction t generalizing N with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,rank_schedule,rank_step,ih]

theorem sorted_largest (a r : ℕ) :
    rank_schedule 2 (List.replicate a true++List.replicate r false) (fun _ => 1) 1 =
      2^(∑ i∈Finset.range r,(a+1+i)) := by
  rw [schedule_append,initial_ones_run,List.length_replicate,
    show 2^a*2=2^(a+1) by rw [pow_succ],free_run _ _ _ (Nat.pow_pos (by decide : 0<2)),free_product_power]

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.free_product
#print axioms Green53MaskSpectrum.free_product_power
#print axioms Green53MaskSpectrum.free_run
#print axioms Green53MaskSpectrum.initial_ones_run
#print axioms Green53MaskSpectrum.sorted_largest
