import FormalConjectures.Wikipedia.BalancedPrimes

/-! # The last displacement in a balanced window is determined by its interior -/

open Finset
namespace BalancedPrimes.WindowCount

noncomputable abbrev primeAt (n : ℕ) := Nat.nth Prime n

def balance (k : ℕ) (u : ℕ → ℤ) : Prop :=
  2*(k:ℤ)*u k = ∑ i ∈ Ioc 0 k, (u (k-i)+u (k+i))

noncomputable def displacement (m j : ℕ) : ℤ := (primeAt (m+j):ℤ) - primeAt m

theorem original_type : (type_of% BalancedPrimes.balanced_primes_order) ↔
    ∀ k>0, {n : ℕ | k≤n ∧ 2*k*primeAt n =
      ∑ i ∈ Ioc 0 k, (primeAt (n-i)+primeAt (n+i))}.Infinite := Iff.rfl

theorem translated_balance {k n : ℕ} (hn : k≤n) :
    balance k (displacement (n-k)) ↔
      2*k*primeAt n = ∑ i ∈ Ioc 0 k, (primeAt (n-i)+primeAt (n+i)) := by
  have center : n-k+k=n := Nat.sub_add_cancel hn
  have terms : (∑ i ∈ Ioc 0 k,
      (displacement (n-k) (k-i)+displacement (n-k) (k+i))) =
      (∑ i ∈ Ioc 0 k, ((primeAt (n-i):ℤ)+primeAt (n+i)))-2*(k:ℤ)*primeAt (n-k) := by
    calc
      _ = ∑ i ∈ Ioc 0 k, (((primeAt (n-i):ℤ)+primeAt (n+i))-2*primeAt (n-k)) := by
        refine sum_congr rfl fun i hi => ?_
        have bound := (mem_Ioc.mp hi).2
        simp only [displacement,show n-k+(k-i)=n-i by omega,show n-k+(k+i)=n+i by omega]
        ring
      _ = _ := by rw [sum_sub_distrib]; simp; ring
  rw [balance,terms]
  simp only [displacement,center]
  have cast_eq : (2*(k:ℤ)*primeAt n = ∑ i ∈ Ioc 0 k, ((primeAt (n-i):ℤ)+primeAt (n+i))) ↔
      2*k*primeAt n = ∑ i ∈ Ioc 0 k, (primeAt (n-i)+primeAt (n+i)) := by exact_mod_cast Iff.rfl
  rw [← cast_eq]; constructor <;> intro h <;> linarith only [h]

theorem endpoint_forced {k : ℕ} (hk : 0<k) {u v : ℕ → ℤ} (hu : balance k u)
    (hv : balance k v) (same : ∀ i<2*k, u i=v i) : u (2*k)=v (2*k) := by
  classical
  have inc : k∈Ioc 0 k := mem_Ioc.mpr ⟨hk,le_rfl⟩
  have inner : (∑ i ∈ (Ioc 0 k).erase k, (u (k-i)+u (k+i))) =
      ∑ i ∈ (Ioc 0 k).erase k, (v (k-i)+v (k+i)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ne,hi⟩ := mem_erase.mp hi
    obtain ⟨pos,bd⟩ := mem_Ioc.mp hi
    rw [same (k-i) (by omega),same (k+i) (by omega)]
  unfold balance at hu hv
  rw [← sum_erase_add _ _ inc] at hu hv
  rw [same k (by omega),inner,same (k-k) (by omega)] at hu
  rw [two_mul]
  linarith only [hu,hv]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.original_type
#print axioms BalancedPrimes.WindowCount.translated_balance
#print axioms BalancedPrimes.WindowCount.endpoint_forced
