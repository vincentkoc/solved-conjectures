import BalancedPrimeWindowShapes

/-! # Encoding an original balanced-prime window by its short shape and first prime -/

open Finset
namespace BalancedPrimes.WindowCount

theorem primeAt_eq (n : ℕ) : primeAt n = Nat.nth Nat.Prime n := by
  have e : (@Prime ℕ _)=Nat.Prime := funext fun n => propext Nat.prime_iff.symm
  simp only [primeAt,e]

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := by
  rw [primeAt_eq]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem primeAt_strict : StrictMono primeAt := by
  intro i j h
  simpa only [primeAt_eq] using (Nat.nth_strictMono Nat.infinite_setOfPred_prime h)

noncomputable def block (k H m : ℕ) : Shape k H := fun i =>
  ⟨min H (primeAt (m+i.val)-primeAt m),Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem block_val {k H m : ℕ} (short : primeAt (m+2*k)-primeAt m ≤ H) (i : Fin (2*k+1)) :
    ((block k H m i).val)=primeAt (m+i.val)-primeAt m := by
  have h := primeAt_strict.monotone (show m+i.val ≤ m+2*k by have := i.isLt; omega)
  exact min_eq_right (by omega)

theorem block_add {k H m : ℕ} (short : primeAt (m+2*k)-primeAt m ≤ H) (i : Fin (2*k+1)) :
    primeAt m + (block k H m i).val = primeAt (m+i.val) := by
  rw [block_val short]; have := primeAt_strict.monotone (Nat.le_add_right m i.val); omega

theorem block_injective {k H m : ℕ} (short : primeAt (m+2*k)-primeAt m ≤ H) :
    Function.Injective (block k H m) := by
  intro i j e
  have h := congrArg (fun t : Fin (H+1) => primeAt m+t.val) e
  simp only [block_add short] at h
  have := primeAt_strict.injective h
  exact Fin.ext (by omega)

theorem block_mem {k H m : ℕ} (short : primeAt (m+2*k)-primeAt m ≤ H)
    (bal : balance k (displacement m)) : block k H m ∈ shapes k H := by
  classical
  have eq (j : ℕ) (h : j<2*k+1) : value (block k H m) j = displacement m j := by
    simp only [value,dif_pos h,block_val short,displacement]
    rw [Nat.cast_sub (primeAt_strict.monotone (Nat.le_add_right m j))]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,?_⟩
  · simp [eq 0 (by omega),displacement]
  · unfold balance at bal ⊢
    rw [eq k (by omega)]
    convert bal using 1
    apply sum_congr rfl
    intro i hi
    have := (mem_Ioc.mp hi).2
    rw [eq (k-i) (by omega),eq (k+i) (by omega)]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.primeAt_eq
#print axioms BalancedPrimes.WindowCount.primeAt_prime
#print axioms BalancedPrimes.WindowCount.primeAt_strict
#print axioms BalancedPrimes.WindowCount.block_val
#print axioms BalancedPrimes.WindowCount.block_add
#print axioms BalancedPrimes.WindowCount.block_injective
#print axioms BalancedPrimes.WindowCount.block_mem
