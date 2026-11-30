import BalancedPrimeBlockCoordinates
import BalancedPrimeShapeSieve

/-! # Counting short balanced windows using pairs of a shape and an initial prime -/

open Finset Real
namespace BalancedPrimes.WindowCount

open scoped Classical in
noncomputable def shortWindows (k H z X N : ℕ) : Finset ℕ :=
  (range N).filter fun m => primeAt (m+2*k)<X ∧ balance k (displacement m) ∧
    z<primeAt m ∧ primeAt (m+2*k)-primeAt m ≤ H

open scoped Classical in
noncomputable def goodShapes (k H : ℕ) := (shapes k H).filter Function.Injective

theorem short_pairs (k H z X N : ℕ) :
    (shortWindows k H z X N).card ≤ ∑ w ∈ goodShapes k H, (starts w z X).card := by
  classical
  let f (m : ℕ) : Sigma (fun _ : Shape k H => ℕ) := ⟨block k H m, primeAt m⟩
  have enc := card_le_card_of_injOn (s:=shortWindows k H z X N)
    (t:=(goodShapes k H).sigma (fun w => starts w z X)) f (by
      intro m hm
      obtain ⟨_,hx,bal,seed,short⟩ := mem_filter.mp hm
      apply mem_sigma.mpr
      constructor
      · exact mem_filter.mpr ⟨block_mem short bal,block_injective short⟩
      · apply mem_filter.mpr
        have lo := primeAt_strict.monotone (Nat.le_add_right m (2*k))
        refine ⟨mem_range.mpr (lo.trans_lt hx),seed,fun i => ?_⟩
        change (primeAt m + (block k H m i).val).Prime
        rw [block_add short]; exact primeAt_prime _)
    (by intro a _ b _ h; exact primeAt_strict.injective (congrArg (fun x => x.2) h))
  simpa only [card_sigma] using enc

theorem short_sieve {k H z X N : ℕ} (hk : 0<k) (hz : 1<z) (level : (z^(4*(2*k+1)))^4 ≤ X) :
    ((shortWindows k H z X N).card:ℝ)*(log ((z:ℝ)+1))^(2*k+1) ≤
      (H+1:ℝ)^(2*k-1)*(6*(exp 4*(1+log (max H (2*(2*k+1))+1:ℕ)))^(2*k+1)*X) := by
  classical
  let W := goodShapes k H
  let M := 6*(exp 4*(1+log (max H (2*(2*k+1))+1:ℕ)))^(2*k+1)*(X:ℝ)
  let L := (log ((z:ℝ)+1))^(2*k+1)
  have lpos : 0 ≤ L := pow_nonneg (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) z])) _
  have mp : 0 ≤ M := by
    have := log_natCast_nonneg (max H (2*(2*k+1))+1)
    dsimp only [M]; positivity
  have cnt : ((shortWindows k H z X N).card:ℝ) ≤ ∑ w ∈ W, ((starts w z X).card:ℝ) := by
    exact_mod_cast short_pairs k H z X N
  have num : (W.card:ℝ) ≤ (H+1:ℝ)^(2*k-1) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (shape_count hk H)
  calc
    _ ≤ (∑ w ∈ W, ((starts w z X).card:ℝ))*L := mul_le_mul_of_nonneg_right cnt lpos
    _ = ∑ w ∈ W, ((starts w z X).card:ℝ)*L := sum_mul ..
    _ ≤ ∑ _w ∈ W, M := sum_le_sum fun w hw => shape_sieve w (mem_filter.mp hw).2 hz level
    _ = (W.card:ℝ)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right num mp

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.short_pairs
#print axioms BalancedPrimes.WindowCount.short_sieve
