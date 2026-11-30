import BalancedPrimeWindowEndpoints

/-! # Packing long windows in a bounded increasing sequence -/

open Finset
namespace BalancedPrimes.WindowCount

theorem span_sum {f : ℕ → ℕ} (mono : Monotone f) {X : ℕ} (cap : ∀ i, f i ≤ X) (r N : ℕ) :
    ∑ i ∈ range N, (f (i+r)-f i)  ≤  r*X := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : (∑ i ∈ range N, (f (i+(r+1))-f (i+r)))  ≤  X := by
      let g (i : ℕ) := f (i+r)
      have hg : Monotone g := fun i j h => mono (Nat.add_le_add_right h r)
      have eq := sum_range_tsub hg N
      simpa only [g,show ∀ i, i+1+r=i+(r+1) by omega] using eq.le.trans ((Nat.sub_le _ _).trans (cap _))
    calc
      _ = ∑ i ∈ range N, ((f (i+r)-f i)+(f (i+(r+1))-f (i+r))) := by
        refine sum_congr rfl fun i _ => ?_
        have h1 := mono (show i ≤ i+r by omega)
        have h2 := mono (show i+r ≤ i+(r+1) by omega)
        omega
      _  ≤  _ := by rw [sum_add_distrib,Nat.succ_mul]; exact Nat.add_le_add ih step

theorem long_spans {f : ℕ → ℕ} (mono : Monotone f) (X H r N : ℕ) :
    H*((range N).filter fun i => f (i+r) ≤ X ∧ H ≤ f (i+r)-f i).card  ≤  r*X := by
  let g (i : ℕ) := min (f i) X
  let S := (range N).filter fun i => f (i+r) ≤ X ∧ H ≤ f (i+r)-f i
  have le (i : ℕ) (hi : i∈S) : H  ≤  g (i+r)-g i := by
    obtain ⟨h,bd⟩ := (mem_filter.mp hi).2
    have h' := (mono (show i ≤ i+r by omega)).trans h
    simpa [g,min_eq_left h,min_eq_left h'] using bd
  calc
    _ = ∑ i ∈ S, H := by simp [S,Nat.mul_comm]
    _  ≤  ∑ i ∈ S, (g (i+r)-g i) := sum_le_sum le
    _  ≤  ∑ i ∈ range N, (g (i+r)-g i) := sum_le_sum_of_subset (filter_subset _ _)
    _  ≤  _ := span_sum (fun i j h => min_le_min_right _ (mono h)) (fun _ => min_le_right _ _) r N

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.span_sum
#print axioms BalancedPrimes.WindowCount.long_spans
