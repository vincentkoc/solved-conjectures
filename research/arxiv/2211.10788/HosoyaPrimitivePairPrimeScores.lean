import HosoyaPrimitivePairLocalFactors
import HosoyaPrimitivePairSignMean

/-! A finite bank rejects exactly the primes dividing at least one of the two coindices. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Finset DicksonDivisors DicksonModels JointCoindexLaw HosoyaCoindexFibres
open Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def primeScore (s : Finset Nat.Primes) (p : ℕ) : ℝ := if oddPair p then
    ∏ q∈s,keep q.val (fun b => primeRoots (model ℤ q.val b) p) else 0

def avoids (s : Finset Nat.Primes) (a : ℕ×ℕ) : Prop :=
  (¬2∣a.1 ∧ ¬2∣a.2) ∧ ∀ q∈s,¬q.val∣a.1 ∧ ¬q.val∣a.2

theorem score_at_prime (s : Finset Nat.Primes) {p : ℕ} [Fact p.Prime] (hp : 11<p) :
    primeScore s p=if avoids s (coindex p,targetIndex p) then 1 else 0 := by
  have odds : oddPair p ↔ ¬2∣coindex p ∧ ¬2∣targetIndex p := by
    rw [source_even hp,target_even hp];rfl
  have one (q : Nat.Primes) : keep q.val (fun b => primeRoots (model ℤ q.val b) p)=
      if ¬q.val∣coindex p ∧ ¬q.val∣targetIndex p then 1 else 0 := by
    unfold keep
    simp only [ne_eq,←target_iff_full hp q.property.pos,←rank_iff_full hp q.property.pos,←HosoyaGlobalRank.coindex_factor_iff hp]
  unfold primeScore
  simp only [odds,one,avoids]
  by_cases o : ¬2∣coindex p ∧ ¬2∣targetIndex p
  · simp only [o.1,o.2,not_false_eq_true,true_and,if_true]
    by_cases none : ∀ q∈s,¬q.val∣coindex p ∧ ¬q.val∣targetIndex p
    · rw [if_pos none];exact prod_eq_one (fun q h => if_pos (none q h))
    · rw [if_neg none]
      push Not at none
      obtain ⟨q,hq,h⟩ := none
      apply prod_eq_zero hq
      apply if_neg
      tauto
  · simp only [if_neg o,not_and_of_not_left _ o,if_false]

def primeBank (m : ℕ) : Finset Nat.Primes := (m.primesLE.subtype Nat.Prime).filter (fun q => Odd q.val)

theorem mem_prime_bank {m : ℕ} {q : Nat.Primes} : q∈primeBank m ↔ q.val ≤ m ∧ Odd q.val := by
  change ((⟨q.val,q.property⟩ : {x : ℕ // Nat.Prime x})∈(m.primesLE.subtype Nat.Prime).filter (fun x => Odd x.val)) ↔ _
  rw [mem_filter,mem_subtype,Nat.mem_primesLE];simp [q.property]

theorem factorial_avoidance {m : ℕ} (large : 2 ≤ m) (a : ℕ×ℕ) :
    avoids (primeBank m) a ↔ (a.1.gcd m.factorial,a.2.gcd m.factorial)=(1,1) := by
  have test (x : ℕ) : x.gcd m.factorial=1 ↔ ∀ q : Nat.Primes,q.val ≤ m → ¬q.val∣x := by
    change x.Coprime m.factorial ↔ _
    rw [←not_iff_not,Nat.Prime.not_coprime_iff_dvd]
    push Not
    constructor
    · rintro ⟨q,pr,dv,f⟩
      exact ⟨⟨q,pr⟩,pr.dvd_factorial.mp f,dv⟩
    · rintro ⟨q,le,dv⟩
      exact ⟨q.val,q.property,dv,q.property.dvd_factorial.mpr le⟩
  rw [Prod.ext_iff]
  simp only [test]
  constructor
  · rintro ⟨even,rest⟩
    have all (q : Nat.Primes) (cap : q.val ≤ m) : ¬q.val∣a.1 ∧ ¬q.val∣a.2 := by
      by_cases eq : q.val=2
      · simpa [eq] using even
      · exact rest q (mem_prime_bank.mpr ⟨cap,q.property.odd_of_ne_two eq⟩)
    exact ⟨fun q le => (all q le).1,fun q le => (all q le).2⟩
  · rintro ⟨h,j⟩
    exact ⟨⟨h ⟨2,by decide⟩ large,j ⟨2,by decide⟩ large⟩,fun q mem =>
      ⟨h q (mem_prime_bank.mp mem).1,j q (mem_prime_bank.mp mem).1⟩⟩

#print axioms score_at_prime
#print axioms factorial_avoidance
end
end Arxiv.«2211.10788».SimultaneousPrimitive
