import HosoyaDetectorLocalMass
import CunninghamFixedOrderAmplifier

/-! A finite product sieve for candidates with no simultaneous Pell nonresidue
at the testing primes in a dyadic band. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset CunninghamChain.CyclicSieve PrimeObstruction
open scoped Classical
noncomputable section

def survivors (Q X A : ℕ) := (range X).filter fun n => hits Q (A+n)=0

private theorem translated_exclusions (k A p : ℕ) [Fact p.Prime] (big : 44 < 2*k)
    (lower : 2*k<p) (res : p%4=3) :
    ∃ R : Finset (ZMod p), R.card=k/3 ∧ ∀ n : ℕ, (n:ZMod p)∈R → p ∈ pellDetectingPrimes (A+n) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out (p:=p.Prime)).pos
  have bias := (abs_le.mp (local_bias (big.trans lower) res)).1
  unfold localMean at bias
  field_simp [ne_of_gt pp] at bias
  have nat : p ≤ 4*(localSet p).card+7 := by exact_mod_cast (show (p:ℝ) ≤ 4*(localSet p).card+7 by linarith only [bias])
  have small : k/3 ≤ (localSet p).card := by omega
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq small
  refine ⟨S.map (Equiv.subRight (A:ZMod p)).toEmbedding,by simpa using card,?_⟩
  intro n hn
  obtain ⟨x,hx,eq⟩ := mem_map.mp hn
  apply mem_localSet.mp
  have h : x-(A:ZMod p)=(n:ZMod p) := eq
  rw [Nat.cast_add,←h,add_sub_cancel]
  exact sub hx

theorem survivor_binomial_bound (k r X A : ℕ) (big : 44<2*k) :
    ((survivors (2*k) X A).card:ℝ)*(((tests (2*k)).card.choose r:ℝ)*((k/3:ℕ)/(4*(k:ℝ)))^r) ≤
      2*((X:ℝ)+2*(((4*k)^r)^2:ℕ)*harmonic (((4*k)^r)^2)) := by
  let q (i : tests (2*k)) := i.val
  have data (i : tests (2*k)) : (q i).Prime ∧ 2*k<q i ∧ q i≤4*k ∧ q i%4=3 := by
    obtain ⟨mem,gt,res⟩ := mem_filter.mp i.property
    have ⟨hi,pr⟩ := Nat.mem_primesLE.mp mem
    exact ⟨pr,gt,by dsimp [q];omega,res⟩
  let (i : tests (2*k)) : Fact (q i).Prime := ⟨(data i).1⟩
  choose R cnt detects using fun i : tests (2*k) =>
    translated_exclusions k A (q i) big (data i).2.1 (data i).2.2.2
  have cop : Pairwise (fun i j => (q i).Coprime (q j)) := fun i j h =>
    (Nat.coprime_primes (data i).1 (data j).1).mpr (fun eq => h (Subtype.ext eq))
  have bound := fixed_order_sieve q cop R (k/3) (4*k) r X
    (fun i => ⟨cnt i,by have := (data i).2.1;omega,(data i).2.2.1⟩)
    (survivors (2*k) X A) (filter_subset ..) (by
      intro n hn i h
      have hit : 0<hits (2*k) (A+n) := card_pos.mpr ⟨q i,mem_filter.mpr ⟨i.property,detects i n h⟩⟩
      have zero := (mem_filter.mp hn).2
      omega)
  simpa only [Fintype.card_coe,Nat.cast_mul,Nat.cast_ofNat] using bound

#print axioms survivor_binomial_bound
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
