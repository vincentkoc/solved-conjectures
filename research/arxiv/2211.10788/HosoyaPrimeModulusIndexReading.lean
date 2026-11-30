import HosoyaPrimeRankWitness
import LucasFibonacciCongruenceClosure

/-! A single prime modulus confines every odd representing index to the signed index class. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open CongruenceClosure

private theorem read_forward {p h n m : ℕ} [Fact p.Prime] (large : 11<p)
    (split : IsSquare (5:ZMod p)) (ns : ¬IsSquare (11:ZMod p))
    (div : h∣fibonacciStepRank p 1) (hn : Odd n) (hm : Odd m) (le : n ≤ m)
    (hit : lucasFibonacciSum n ≡ lucasFibonacciSum m [MOD p]) : n ≡ m [MOD h] := by
  have eq : n+(m-n)=m := by omega
  have he : Even (m-n) := by
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb⟩ := hm
    exact ⟨b-a,by omega⟩
  apply (Nat.modEq_iff_dvd' le).mpr
  apply div.trans
  apply (fibonacciStepRank_dvd_iff p 1 _).mpr
  simpa using split_odd_gap large split ns hn he (by simpa only [eq] using hit.symm)

theorem read_class_of_rank {p h : ℕ} [Fact p.Prime] (large : 11<p)
    (split : IsSquare (5:ZMod p)) (ns : ¬IsSquare (11:ZMod p)) (div : h∣fibonacciStepRank p 1)
    {n m : ℕ} (hn : Odd n) (hm : Odd m) (hit : lucasFibonacciSum n ≡ lucasFibonacciSum m [MOD p]) :
    n ≡ m [MOD h] := by
  obtain h|h := le_total n m
  · exact read_forward large split ns div hn hm h hit
  · exact (read_forward large split ns div hm hn h hit.symm).symm

theorem prime_reads_odd_class {q : ℕ} (prime : q.Prime) (odd : Odd q) (k B : ℕ) :
    ∃ p>B, p.Prime ∧ ∀ n m : ℕ, Odd n → Odd m →
      lucasFibonacciSum n ≡ lucasFibonacciSum m [MOD p] → n ≡ m [MOD q^k] := by
  obtain ⟨p,big,pr,large,split,ns,div⟩ := prime_with_rank_power prime odd k B
  let : Fact p.Prime := ⟨pr⟩
  exact ⟨p,big,pr,fun _ _ => read_class_of_rank large split ns div⟩

theorem signed_divisor_of_read {p q : ℕ} [Fact p.Prime] (odd : Odd q) {w : ℤ}
    (hw : Odd w) (div : (q:ℤ)∣w)
    (read : ∀ n m : ℕ, Odd n → Odd m → lucasFibonacciSum n ≡ lucasFibonacciSum m [MOD p] → n ≡ m [MOD q]) :
    ∀ n : ℕ, Odd n → (lucasFibonacciSum n:ZMod p)=signed w → q∣n := by
  obtain ⟨v,rfl⟩ := div
  have ov : Odd v := (Int.odd_mul.mp hw).2
  obtain ⟨c,hc⟩ := ov
  have eq : (q:ℤ)+((2*q:ℕ):ℤ)*c=q*v := by push_cast; rw [hc];ring
  obtain ⟨t,ht⟩ := signed_progression_hit p (2*q) q c
  rw [eq] at ht
  intro n hn hit
  have hm : Odd (q+2*q*t) := odd.add_even ⟨q*t,by ring⟩
  have cl := read n _ hn hm ((ZMod.natCast_eq_natCast_iff ..).mp (hit.trans ht.symm))
  have dv : q∣q+2*q*t := ⟨1+2*t,by ring⟩
  exact (Nat.modEq_zero_iff_dvd.mp (cl.trans (Nat.modEq_zero_iff_dvd.mpr dv)))

theorem prime_confines_signed_divisor {q : ℕ} (prime : q.Prime) (odd : Odd q) {w : ℤ}
    (hw : Odd w) (div : (q:ℤ)∣w) (B : ℕ) :
    ∃ p>B, p.Prime ∧ ∀ n : ℕ, Odd n → (lucasFibonacciSum n:ZMod p)=signed w → q∣n := by
  obtain ⟨p,big,pr,read⟩ := prime_reads_odd_class prime odd 1 B
  let : Fact p.Prime := ⟨pr⟩
  exact ⟨p,big,pr,signed_divisor_of_read odd hw div (by simpa only [pow_one] using read)⟩

#print axioms read_class_of_rank
#print axioms signed_divisor_of_read
#print axioms prime_reads_odd_class
#print axioms prime_confines_signed_divisor
end Arxiv.«2211.10788».PrimeIndexSeparation
