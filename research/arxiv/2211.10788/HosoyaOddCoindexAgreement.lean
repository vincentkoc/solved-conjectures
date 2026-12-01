import HosoyaDyadicIndexStrata
import HosoyaSymmetricTowerMass

/-! A finite bank of odd prime powers detects every possible discrepancy on bounded coindices after the dyadic test. -/
namespace Arxiv.«2211.10788».PrimeIndexStrata
open Finset Polynomial DicksonDivisors HosoyaCoindexFibres JointCoindexLaw DicksonModels PrimaryObstructions
open AlmostPrimeSupport Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

def oddTests (s : Finset Nat.Primes) (r p : ℕ) : Prop :=
  ∀ l∈s, ∀ e : ℕ, 0<e → e≤r →
    (0<primeRoots (model ℤ (l.val^e) false) p ↔ 0<primeRoots (model ℤ (l.val^e) true) p)

theorem one_test {p n : ℕ} [Fact p.Prime] (big : 11<p) (pos : 0<n) :
    (0<primeRoots (model ℤ n false) p ↔ 0<primeRoots (model ℤ n true) p) ↔
    ((groupSize p).gcd n∣coindex p ↔ (groupSize p).gcd n∣targetIndex p) := by
  rw [source_model_card,source_card big,target_model_card big pos,target_fibre_card big]
  have gp : 0<(groupSize p).gcd n := Nat.gcd_pos_of_pos_right _ pos
  by_cases a : (groupSize p).gcd n∣coindex p <;> by_cases b : (groupSize p).gcd n∣targetIndex p <;> simp [a,b,gp]

theorem equal_gives_tests {p : ℕ} [Fact p.Prime] (big : 11<p) (eq : coindex p=targetIndex p)
    (s : Finset Nat.Primes) (r : ℕ) : oddTests s r p := by
  intro l _ e _ _
  rw [one_test big (pow_pos l.property.pos e),eq]

private theorem divide_from_towers {i j M B r : ℕ} (s : Finset Nat.Primes) (ip : 0 < i) (jp : 0<j)
    (bound : i≤B) (depth : B≤r) (di : i∣M)
    (cover : ∀ l : Nat.Primes,Odd l.val → l.val≤B → l∈s)
    (two : ∀ e : ℕ,2^e∣i → 2^e∣j)
    (odd : ∀ l∈s,∀ e : ℕ,0<e → e≤r → M.gcd (l.val^e)∣i → M.gcd (l.val^e)∣j) : i∣j := by
  apply (Nat.factorization_prime_le_iff_dvd ip.ne' jp.ne').mp
  intro q prime
  apply (prime.pow_dvd_iff_le_factorization jp.ne').mp
  let e := i.factorization q
  have dv : q^e∣i := Nat.ordProj_dvd i q
  by_cases qt : q=2
  · subst q;exact two _ dv
  · by_cases zero : e=0
    · change q^e∣j
      simp [zero]
    · have pos : 0<e := Nat.pos_of_ne_zero zero
      have qp : q∣i := (dvd_pow_self q zero).trans dv
      have inBank := cover ⟨q,prime⟩ (prime.odd_of_ne_two qt) ((Nat.le_of_dvd ip qp).trans bound)
      have size : e ≤ i := (Nat.lt_pow_self prime.one_lt).le.trans (Nat.le_of_dvd ip dv)
      have h := odd ⟨q,prime⟩ inBank e pos (size.trans (bound.trans depth))
      change M.gcd (q^e)∣i → M.gcd (q^e)∣j at h
      rw [Nat.gcd_eq_right (dv.trans di)] at h
      exact h dv

theorem finite_order_test {p B r : ℕ} [Fact p.Prime] (big : 11<p) (s : Finset Nat.Primes)
    (src : coindex p≤B) (tgt : targetIndex p≤B) (depth : B≤r)
    (cover : ∀ l : Nat.Primes,Odd l.val → l.val≤B → l∈s)
    (stratum : ¬IsSquare (-1:ZMod p) ∨ ¬IsSquare (5:ZMod p)) :
    coindex p=targetIndex p ↔ IsSquare (-11:ZMod p) ∧ oddTests s r p := by
  constructor
  · intro eq
    refine ⟨(dyadic_gate big stratum).mp (fun e => by rw [eq]),equal_gives_tests big eq s r⟩
  · rintro ⟨parity,bank⟩
    have two := (dyadic_gate big stratum).mpr parity
    have odd (l : Nat.Primes) (mem : l∈s) (e : ℕ) (pos : 0<e) (small : e≤r) :=
      (one_test big (pow_pos l.property.pos e)).mp (bank l mem e pos small)
    have di : coindex p∣groupSize p := Nat.div_dvd_of_dvd (order_divisors big).2
    have dj : targetIndex p∣groupSize p := Nat.div_dvd_of_dvd (order_divisors big).1
    have ip : 0<coindex p := Nat.div_pos (Nat.le_of_dvd (group_positive big) (order_divisors big).2) (index_rank_pos p)
    have jp := target_index_pos big
    apply Nat.dvd_antisymm
    · exact divide_from_towers s ip jp src depth di cover (fun e => (two e).mp) (fun l m e h k => (odd l m e h k).mp)
    · exact divide_from_towers s jp ip tgt depth dj cover (fun e => (two e).mpr) (fun l m e h k => (odd l m e h k).mpr)

#print axioms finite_order_test
end
end Arxiv.«2211.10788».PrimeIndexStrata
