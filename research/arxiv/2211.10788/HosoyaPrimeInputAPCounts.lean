import HosoyaPrimeInputModuli
import CunninghamPrivateFactorScales

/-! Prime counts in sets of rank residues, including nonunit classes. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset ElliottHalberstamConjecture CunninghamChain.PrimeSeedSieve
open CunninghamChain.PrivateFactors IndexDivisors

private theorem count_class (x M : ℕ) (mp : 0<M) (a : ZMod M) :
    (((x.primesLE.filter fun p : ℕ => (p:ZMod M)=a).card):ℝ) ≤
      x.primeCounting/(M.totient:ℝ)+E x M+1 := by
  classical
  let _ : NeZero M := ⟨mp.ne'⟩
  by_cases u : IsUnit a
  · obtain ⟨b,rfl⟩ := u
    have eq : (x.primesLE.filter fun p : ℕ => (p:ZMod M)=b).card=x.primeCountingMod M b := by
      unfold Nat.primeCountingMod
      congr 1
      ext n
      simp only [mem_filter,Nat.mem_primesLE,mem_range]
      simp only [Nat.lt_succ_iff, and_assoc]
    rw [eq]
    have err : |(x.primeCountingMod M b:ℝ)-x.primeCounting/(M.totient:ℝ)| ≤ E x M :=
      le_ciSup_of_le (Finite.bddAbove_range _) b le_rfl
    linarith [(abs_le.mp err).2]
  · have one : (x.primesLE.filter fun p : ℕ => (p:ZMod M)=a).card≤1 := by
      apply card_le_one.mpr
      intro p hp t ht
      obtain ⟨pr,pa⟩ := mem_filter.mp hp
      obtain ⟨tr,ta⟩ := mem_filter.mp ht
      have pp := (Nat.mem_primesLE.mp pr).2
      have tp := (Nat.mem_primesLE.mp tr).2
      have pm : p∣M := by
        by_contra no
        exact u (pa ▸ (ZMod.isUnit_iff_coprime p M).mpr (pp.coprime_iff_not_dvd.mpr no))
      have eq := (ZMod.natCast_eq_natCast_iff p t M).mp (pa.trans ta.symm)
      exact (Nat.prime_dvd_prime_iff_eq pp tp).mp ((eq.dvd_iff pm).mp (dvd_refl p))
    have cr : (((x.primesLE.filter fun p : ℕ => (p:ZMod M)=a).card):ℝ) ≤ 1 := by exact_mod_cast one
    linarith [E_nonneg x M mp,div_nonneg (Nat.cast_nonneg (α:=ℝ) x.primeCounting) (Nat.cast_nonneg (α:=ℝ) M.totient)]

/-- Distinct residue classes give a prime count bound even when some
classes contain primes dividing the modulus. -/
theorem count_joint (f : Polynomial ℤ) (x r d q : ℕ) (qp : q.Prime) :
    (((x.primesLE.filter fun p : ℕ => (q:ℤ)∣f.eval (p:ℤ) ∧ q∣lucasFibonacciSum (r+d*p)).card):ℝ) ≤
      ((jointHits f r d q (modulus q)).card:ℝ)*
        (x.primeCounting/((modulus q).totient:ℝ)+E x (modulus q)+1) := by
  classical
  let R := jointHits f r d q (modulus q)
  let A (a : ℕ) := x.primesLE.filter fun p : ℕ => (p:ZMod (modulus q))=(a:ZMod (modulus q))
  have sub : (x.primesLE.filter fun p : ℕ => (q:ℤ)∣f.eval (p:ℤ) ∧ q∣lucasFibonacciSum (r+d*p))⊆R.biUnion A := by
    intro p h
    obtain ⟨px,hf,hu⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨p%modulus q,joint_mod qp hf hu,mem_filter.mpr ⟨px,by simp⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ a∈R,((A a).card:ℝ) := by exact_mod_cast le
    _ ≤ ∑ _a∈R,(x.primeCounting/((modulus q).totient:ℝ)+E x (modulus q)+1) :=
      sum_le_sum fun a _ => count_class x (modulus q) (Nat.mul_pos qp.pos (returnRank_spec qp).1) a
    _ = _ := by simp only [sum_const,nsmul_eq_mul,R]

/-- Every prime modulus produced by a prime below the cutoff is charged
at most once in the full Bombieri–Vinogradov sum. -/
theorem error_budget (x y : ℕ) (S : Finset ℕ) (hs : ∀ q∈S,q.Prime ∧ q≠2 ∧ q<y) :
    ∑ q∈S,E x (modulus q) ≤ ∑ m∈Icc 1 (y*y),E x m := by
  have sub : S.image modulus ⊆ Icc 1 (y*y) := by
    intro m hm
    obtain ⟨q,mem,rfl⟩ := mem_image.mp hm
    obtain ⟨qp,_,hi⟩ := hs q mem
    exact mem_Icc.mpr ⟨Nat.mul_pos qp.pos (returnRank_spec qp).1,Nat.mul_le_mul hi.le ((rank_le qp).trans hi)⟩
  rw [←sum_image (f:=fun k => E x k) (g:=modulus) (s:=S) (by
    intro q hq t ht eq
    exact modulus_inj (hs q hq).1 (hs t ht).1 (hs q hq).2.1 (hs t ht).2.1 eq)]
  exact sum_le_sum_of_subset_of_nonneg sub (fun m hm _ => E_nonneg x m (mem_Icc.mp hm).1)

#print axioms count_joint
#print axioms error_budget
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
