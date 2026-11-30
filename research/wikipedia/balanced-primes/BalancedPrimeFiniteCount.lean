import BalancedPrimeShortWindows
import BalancedPrimeLongWindows

/-! # A finite count for the original balanced-prime indices -/

open Finset Real
namespace BalancedPrimes.WindowCount

open scoped Classical in
noncomputable def indices (k N : ℕ) : Finset ℕ :=
  (range N).filter fun n => k≤n ∧ 2*k*primeAt n =
    ∑ i ∈ Ioc 0 k, (primeAt (n-i)+primeAt (n+i))

theorem split_count (k H z X N : ℕ) (hx : primeAt (N+k) ≤ X) :
    (indices k N).card ≤ z+1 +
      ((range N).filter fun m => primeAt (m+2*k) ≤ X ∧ H ≤ primeAt (m+2*k)-primeAt m).card +
      (shortWindows k H z X N).card := by
  classical
  let S := (range N).filter fun m => primeAt m ≤ z
  let T := (range N).filter fun m => primeAt (m+2*k) ≤ X ∧ H ≤ primeAt (m+2*k)-primeAt m
  let W := shortWindows k H z X N
  have cnt : S.card ≤ z+1 := by
    have b := card_le_card_of_injOn (s:=S) (t:=range (z+1)) primeAt
      (fun m h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)) primeAt_strict.injective.injOn
    simpa using b
  have cov := card_le_card_of_injOn (s:=indices k N) (t:=(S∪T)∪W) (fun n => n-k) (by
    intro n hn
    obtain ⟨hn,kn,bal⟩ := mem_filter.mp hn
    have nN := mem_range.mp hn
    have mN : n-k ∈ range N := mem_range.mpr (by omega)
    have last : primeAt (n-k+2*k)<X := (primeAt_strict (show n-k+2*k<N+k by omega)).trans_le hx
    by_cases low : primeAt (n-k) ≤ z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mN,low⟩))
    by_cases wide : H ≤ primeAt (n-k+2*k)-primeAt (n-k)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mN,last.le,wide⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mN,last,(translated_balance kn).2 bal,lt_of_not_ge low,le_of_not_ge wide⟩))
    (by
      intro a ha b hb h
      have ka := (mem_filter.mp ha).2.1
      have kb := (mem_filter.mp hb).2.1
      dsimp at h; omega)
  exact cov.trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right cnt _)) _))

theorem finite_bound {k H z X N : ℕ} (hk : 0<k) (hH : 0<H) (hz : 1<z)
    (hx : primeAt (N+k) ≤ X) (level : (z^(4*(2*k+1)))^4 ≤ X) :
    ((indices k N).card:ℝ) ≤ z+1 + 2*k*X/H +
      ((H+1:ℝ)^(2*k-1)*(6*(exp 4*(1+log (max H (2*(2*k+1))+1:ℕ)))^(2*k+1)*X)) /
        (log ((z:ℝ)+1))^(2*k+1) := by
  let L := ((range N).filter fun m => primeAt (m+2*k) ≤ X ∧ H ≤ primeAt (m+2*k)-primeAt m).card
  have lp : 0 < log ((z:ℝ)+1) := log_pos (by exact_mod_cast (show 1<z+1 by omega))
  have bound : (L:ℝ) ≤ 2*k*X/H := by
    apply (le_div_iff₀ (by exact_mod_cast hH)).mpr
    have c := long_spans primeAt_strict.monotone X H (2*k) N
    dsimp only [L]
    rw [mul_comm]; exact_mod_cast c
  have sh := (le_div_iff₀ (pow_pos lp (2*k+1))).2 (short_sieve (H:=H) (N:=N) hk hz level)
  have b : ((indices k N).card:ℝ) ≤ (z+1:ℝ)+L+(shortWindows k H z X N).card := by
    exact_mod_cast split_count k H z X N hx
  linarith only [b,bound,sh]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.split_count
#print axioms BalancedPrimes.WindowCount.finite_bound
