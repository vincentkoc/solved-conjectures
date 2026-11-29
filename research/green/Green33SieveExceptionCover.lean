import Green33SievePeriodic
import Green33QuotientExceptionalCount

/-! Partition the moduli at the rounded size bound by their splitting prime
divisors and by the gap above the preceding square. -/
namespace Green33OrderSieve
open Finset Green33LongShift Green33CoreSpectrum Green33ReflectionRigidity
open scoped Classical Pointwise

def positivePrime (p:ℕ):ℕ+ := Nat.succPNat (p-1)

def factors (S:Finset ℕ):Finset ℕ+ := S.image positivePrime

private theorem value {p:ℕ} (h:eligible p):(positivePrime p).val=p := by
  change p-1+1=p
  exact Nat.sub_add_cancel h.1.one_le

theorem factor_eligible {S:Finset ℕ} (ok:∀ p∈S,eligible p) :
    ∀ t∈factors S,Odd t.val ∧ 1<t.val := by
  intro t ht
  obtain ⟨p,hp,rfl⟩:=mem_image.mp ht
  rw [value (ok p hp)]
  exact ⟨eligible_odd (ok p hp),(ok p hp).1.one_lt⟩

/-- The exceptional count for all orders is controlled by the finite-factor
count and ten elementary periodic counts for the remaining orders. -/
theorem partition_bound (S:Finset ℕ) (ok:∀ p∈S,eligible p) (N:ℕ) :
    let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
    exceptionCount N≤factorCount (factors S) N+((10^216)^2+2)+
      10*((K/period S+1)*(period S).totient) := by
  classical
  let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
  let M:ℕ:=10^216
  let used:=(range N).filter fun n=>roundedException n ∧ ∃ t∈factors S,t.val∣n+1
  let slots (j:ℕ):=(range K).filter fun m=>∀ p∈S,¬p∣m^2+j
  let read (j m:ℕ):=(m^2+j)/2-1
  let images (i:ℕ):=(slots (i+1)).image (read (i+1))
  let rem:=(range 10).biUnion images
  have sub:(range N).filter roundedException⊆(used∪range (M^2+2))∪rem := by
    intro n hn
    obtain ⟨idx,exc⟩:=mem_filter.mp hn
    by_cases hit:∃ p∈S,p∣n+1
    · obtain ⟨p,hp,dv⟩:=hit
      apply mem_union_left
      apply mem_union_left
      exact mem_filter.mpr ⟨idx,exc,positivePrime p,mem_image_of_mem _ hp,value (ok p hp) ▸ dv⟩
    obtain ⟨A,full,rounded,asym⟩:=exc
    let q:=Nat.succPNat n
    change A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊ at rounded
    by_cases big:M≤A.card
    · apply mem_union_right
      have bound:=Green33Coset.square_gap (q:=q) A full (by exact_mod_cast big) asym
      have qle:q.val≤N:=mem_range.mp idx
      have size:A.card≤K := rounded.trans (Nat.ceil_le_ceil (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (show (q:ℝ)≤N by exact_mod_cast qle) (by norm_num))))
      have one:1≤A.card:=(show 1≤M by decide).trans big
      have less:(A.card:ℝ)<Real.sqrt (2*(q:ℝ))+1 :=
        (Nat.cast_le.mpr rounded).trans_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
      have left:((A.card-1:ℕ):ℝ)<Real.sqrt (2*(q:ℝ)) := by
        rw [Nat.cast_sub one,Nat.cast_one];linarith
      have sq:=pow_lt_pow_left₀ left (Nat.cast_nonneg _) (by decide : (2:ℕ)≠0)
      rw [Real.sq_sqrt (by positivity)] at sq
      have strict:(A.card-1)^2<2*q.val := by exact_mod_cast sq
      let m:=A.card-1
      change 2*(n+1) ≤ m^2+10 at bound
      change m^2<2*(n+1) at strict
      let i:=2*(n+1)-m^2-1
      have gap:m^2+(i+1)=2*(n+1) := by dsimp only [i];omega
      have small:i<10 := by omega
      apply mem_biUnion.mpr
      refine ⟨i,mem_range.mpr small,mem_image.mpr ⟨m,mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
      · apply mem_range.mpr
        change A.card-1<K
        omega
      · intro p hp dv
        rw [gap] at dv
        rcases (ok p hp).1.dvd_mul.mp dv with two|modulus
        · have eq:p=2:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left (ok p hp).1.ne_one
          exact (by decide : ¬Odd 2) (eq ▸ eligible_odd (ok p hp))
        · exact hit ⟨p,hp,modulus⟩
      · dsimp only [read];rw [gap];omega
    · apply mem_union_left
      apply mem_union_right
      have order:=order_bound A full
      rw [ZMod.card] at order
      change 2*(n+1)≤A.card^2+2 at order
      have sm:=Nat.pow_lt_pow_left (lt_of_not_ge big) (by decide : (2:ℕ)≠0)
      exact mem_range.mpr (by omega)
  have oneImage (i:ℕ) (hi:i∈range 10): (images i).card≤(K/period S+1)*(period S).totient := by
    exact card_image_le.trans (periodic_count S ok (i+1) K (by omega) (mem_range.mp hi))
  have cap:rem.card≤10*((K/period S+1)*(period S).totient) := by
    apply (card_biUnion_le ..).trans
    simpa using (sum_le_sum oneImage)
  have all:=(card_le_card sub).trans (card_union_le ..)
  have init:=card_union_le used (range (M^2+2))
  rw [card_range] at init
  exact all.trans (add_le_add init cap)

#print axioms factor_eligible
#print axioms partition_bound
end Green33OrderSieve
